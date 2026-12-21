import ZilberPink.BKUConstantGainProject
import ZilberPink.BKUConstantGainSlices
import ZilberPink.CFFamily
import ZilberPink.ABAPower

/-!
# Adding a slot above a fixed coefficient tuple

If a closed input in a coefficient family has infinitely many
complex optima, arithmetic competitors on the next power force
strict growth of the joint orbit gain. The coefficient tuple may
be transcendental.
-/

namespace ZilberPink.Coordinates.RelativeExcess

open Set ModelObj ProjectiveModel WeightedVariation
noncomputable section
variable {B : ModelObj} {w : ℤ} (hb : B.M.StableOverAlgebraics) (W : WeightedVariation B.M w)
    (D : ModelObj) (hd : D.M.StableOverAlgebraics) (R : D.X → Set B.X) (b : D.X)
    (hc : D.ClosedFamily B R) (he : ∀ σ t, hb.act σ '' R t = R (hd.act σ t))
    (hs : IsClosed (R b)) (S : Set B.X) (hi : {Z ∈ optima W.V.data.e (inside (R b)) | ((Z : Set B.X) ∩ S).Nonempty}.Infinite)

/-- The parameter has no Hodge factor of its own. -/
def parameterGain (n : ℕ) (x : (D.power B n).X) : ℤ :=
  (D.joint B W n).V.envelopeGain (B:=D.power B n) (D.power_stable B hd hb n) (ZilberPink.point x)

include hc he hs hi in
private theorem next_gain {m : ℕ} (x : (D.power B m).X) (hx : x ∈ (D.packed B).input R m)
    (hx' : D.param B m x = b) (hxS : ∀ i, D.slot B m i x ∈ S)
    (hf : CMSweep.ArithmeticCompetitors (S:=D.power B (m+1)) (D.joint B W (m+1)).V) :
    ∃ y ∈ (D.packed B).input R (m+1), D.param B (m+1) y = b ∧
      (∀ i, D.slot B (m+1) i y ∈ S) ∧ parameterGain hb W D hd m x < parameterGain hb W D hd (m+1) y := by
  let A := D.power B m
  let ha := D.power_stable B hd hb m
  let C : Set (A.product B).X := (D.packed B).input R (m+1)
  let H : (A.product B).M.StableOverAlgebraics := A.M.stableOverAlgebraics_segre B.M ha hb
  let U := D.joint B W m
  let T := U.V.productSum W.V (W.weight.trans U.weight.symm)
  let j : Subvariety B.X → Subvariety (A.product B).X := A.M.productVariety B.M (ZilberPink.point x)
  have hc' : IsClosed C := D.closed_inputs B R hc (m+1)
  have hC : Chow.DefinedOverAlgebraics (A.product B).M.chow C :=
    D.input_definedOverAlgebraics B hd hb R he (m+1) hc'
  have hS (u : B.X) : (⟨x,u⟩ : (A.product B).X) ∈ C ↔ u ∈ R b := by
    exact (D.input_succ B R m ⟨x,u⟩).trans (by simp only [hx,hx',true_and])
  rw [D.joint_succ] at hf
  have hp := hf _ (hc'.inter ((ha.envelope (ZilberPink.point x)).isClosed.preimage (A.M.regular_fst B.M).continuous))
  let F := {Z ∈ optima W.V.data.e (inside (R b)) |
    T.envelopeGain (B:=A.product B) H (j Z) ≤ U.V.envelopeGain (B:=A) ha (ZilberPink.point x)}
  have hF : F.Finite := finite_slice_gain (A:=A) (B:=B) (W:=T) (U:=U.V) (V:=W.V) ha hb
    (Variation.directSum_quotient_right ..).representation (Variation.directSum_quotient_left ..).representation
    x hS hC hs hp
  obtain ⟨Z,⟨hZ,u,hu,huS⟩,hg⟩ := not_subset.mp
    (show ¬ {Z ∈ optima W.V.data.e (inside (R b)) | ((Z : Set B.X) ∩ S).Nonempty} ⊆ F from fun h => hi (hF.subset h))
  have ht : U.V.envelopeGain (B:=A) ha (ZilberPink.point x) < T.envelopeGain (B:=A.product B) H (j Z) :=
    lt_of_not_ge fun h => hg ⟨hZ,h⟩
  let y : (D.power B (m+1)).X := ⟨x,u⟩
  refine ⟨y,(hS u).mpr (hZ.1 hu),hx',fun i => Fin.cases huS hxS i,?_⟩
  unfold parameterGain
  rw [D.joint_succ]
  exact ht.trans_le (T.envelopeGain_le_point (B:=A.product B) H (Y:=j Z) (x:=y) ⟨rfl,hu⟩)

include hc he hs hi in
theorem large_gain_of_infinite {n : ℕ}
    (hf : CMSweep.ArithmeticCompetitors (S:=origin.power B n) (origin.joint B W n).V) :
    ∃ y ∈ (D.packed B).input R n, D.param B n y = b ∧ (∀ i, D.slot B n i y ∈ S) ∧
      (n:ℤ) ≤ parameterGain hb W D hd n y := by
  have h (m : ℕ) (hm : m ≤ n) :
      ∃ y ∈ (D.packed B).input R m, D.param B m y = b ∧ (∀ i, D.slot B m i y ∈ S) ∧
        (m:ℤ) ≤ parameterGain hb W D hd m y := by
    induction m with
    | zero =>
      refine ⟨b,by rw [D.input_zero];exact mem_univ _,rfl,fun i => i.elim0,?_⟩
      exact (D.joint B W 0).V.envelopeGain_nonneg (B:=D.power B 0) _ _
    | succ m ih =>
      obtain ⟨x,hx,hx',hxS,hg⟩ := ih (by omega)
      obtain ⟨y,hy,hy',hyS,ht⟩ := next_gain hb W D hd R b hc he hs S hi x hx hx' hxS
        (competitors_of_power hb W D hd (Nat.succ_pos m) hm hf)
      exact ⟨y,hy,hy',hyS,by omega⟩
  exact h n le_rfl

end
end ZilberPink.Coordinates.RelativeExcess
