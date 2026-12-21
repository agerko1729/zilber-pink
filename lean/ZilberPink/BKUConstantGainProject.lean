import ZilberPink.BKUAnchorSlots
import ZilberPink.BKUAnchorRelative
import ZilberPink.BFGraph
import ZilberPink.FrozenOneArithmetic

/-!
# Projecting away parameters and repeating slots

Arithmetic competitors on one ordinary power suffice on all
positive lower powers with any stable parameter model.
-/

namespace ZilberPink.Coordinates.RelativeExcess

open Function Set ModelObj WeightedVariation
noncomputable section
variable {B : ModelObj} {w : ℤ} (hb : B.M.StableOverAlgebraics) (W : WeightedVariation B.M w)
    (D : ModelObj) (hd : D.M.StableOverAlgebraics) {m n : ℕ}

include hb hd in
private theorem exists_slots (hm : 0 < m) (hn : m ≤ n) :
    ∃ (f : (D.power B m).X → (origin.power B n).X)
      (hf : (D.power B m).M.RegularInCharts (origin.power B n).M f),
      (∀ x i, ∃ j, origin.slot B n i (f x) = D.slot B m j x) ∧
      (∀ σ t, f ((D.power_stable B hd hb m).act σ t) = (origin.power_stable B origin_stable hb n).act σ (f t)) ∧
      ((origin.joint B W n).V.pullback hf).LocalHodgeRepresentation (D.joint B W m).V := by
  let A := D.power B m
  let z := Classical.arbitrary origin.X
  let s (i : Fin n) : Fin m := ⟨i.val % m,Nat.mod_lt _ hm⟩
  have ht (i : Fin m) : s (Fin.castLE hn i) = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  let g : A.X → origin.X := fun _ => z
  let k : Fin n → A.X → B.X := fun i => D.slot B m (s i)
  let hg := A.M.regular_const origin.M z
  let hk := fun i => D.slot_regular B m (s i)
  let f := A.powerMap origin B g k
  let hf : A.M.RegularInCharts (origin.power B n).M f := A.regular_powerMap origin B hg hk
  refine ⟨f,hf,fun x i => ⟨s i,A.slot_powerMap origin B g k i x⟩,?_,?_⟩
  · intro σ y
    apply slot_ext (B:=B) (n:=n)
    intro i
    rw [origin.slot_act B origin_stable hb]
    simp only [f,slot_powerMap,k,D.slot_act B hd hb]
  change (pullback hf (origin.joint B W n)).V.LocalHodgeRepresentation (D.joint B W m).V
  rw [show pullback hf (origin.joint B W n) = _ from A.pullback_joint_powerMap origin B W hg hk]
  apply representation_sum (D.slotList B W m)
  intro U hU
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hU
  apply (quotient_of_mem ?_).representation
  refine List.mem_ofFn.mpr ⟨Fin.castLE hn i,?_⟩
  exact congrArg (fun j => pullback (D.slot_regular B m j) W) (ht i)

include hb hd in
theorem competitors_of_power (hm : 0 < m) (hn : m ≤ n)
    (hf : CMSweep.ArithmeticCompetitors (S:=origin.power B n) (origin.joint B W n).V) :
    CMSweep.ArithmeticCompetitors (S:=D.power B m) (D.joint B W m).V := by
  obtain ⟨f,hg,_,he,hr⟩ := exists_slots hb W D hd hm hn
  exact (hf.pullback hg (D.power_stable B hd hb m) (origin.power_stable B origin_stable hb n) he).representation hr

include hb hd in
theorem exists_power_gain (hm : 0 < m) (hn : m ≤ n) (x : (D.power B m).X) :
    ∃ y : (origin.power B n).X, (∀ i, ∃ j, origin.slot B n i y = D.slot B m j x) ∧
      (D.joint B W m).V.envelopeGain (B:=D.power B m) (D.power_stable B hd hb m) (ZilberPink.point x) ≤
      (origin.joint B W n).V.envelopeGain (B:=origin.power B n) (origin.power_stable B origin_stable hb n)
        (ZilberPink.point y) := by
  obtain ⟨f,hg,hs,he,hr⟩ := exists_slots hb W D hd hm hn
  let ha := D.power_stable B hd hb m
  let hh := origin.power_stable B origin_stable hb n
  let Y := ZilberPink.point x
  have hy : hg.imageClosure Y = ZilberPink.point (f x) :=
    image_point (A:=D.power B m) (B:=origin.power B n) hg (singleton_subset_iff.mpr rfl)
  have h := hr.increment (D.power B m).smooth (ha.le_envelope Y)
  refine ⟨f x,hs x,?_⟩
  rw [←hy,←Variation.envelopeGain_pullback (B:=origin.power B n) (A:=D.power B m) _ hh ha hg he]
  change (D.joint B W m).V.envelopeGain (B:=D.power B m) ha Y ≤
    ((origin.joint B W n).V.pullback hg).envelopeGain (B:=D.power B m) ha Y
  unfold Variation.envelopeGain
  omega

end
end ZilberPink.Coordinates.RelativeExcess
