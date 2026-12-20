import ZilberPink.GaugeRigidityOrbit

/-!
# Unipotent loops and filtered Lie rigidity

A unipotent isometry on the filtration-preserving ideal
must fix it pointwise. Generation by such elements up to
finite index therefore rules out this ideal.
-/

namespace ZilberPink.Coordinates

open Matrix Set
noncomputable section

variable {r : ℕ}

namespace RationalChange

def vectorStabilizer (v : Vec r) : Subgroup (RationalChange r) where
  carrier := {e | e.l.mulVec v = v}
  one_mem' := one_mulVec v
  mul_mem' := by
    intro a b ha hb
    change (a*b).l.mulVec v = v
    rw [mul_l,← mulVec_mulVec,hb,ha]
  inv_mem' := by
    intro a ha
    change a⁻¹.l.mulVec v = v
    have h := congrArg a.v.mulVec ha
    simpa only [mulVec_mulVec,a.vl,one_mulVec,inv_l] using h.symm

end RationalChange

namespace Variation

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {z : X}

theorem finiteOrbit_of_finiteIndex {v : Vec r} {H : Subgroup (RationalChange r)}
    (hh : H ≤ RationalChange.vectorStabilizer v) (hi : H.relIndex (V.monodromyGroup z) ≠ 0) :
    V.FiniteMonodromyOrbit z v := by
  let Γ := V.monodromyGroup z
  haveI : (H.subgroupOf Γ).FiniteIndex := ⟨hi⟩
  let T := Γ ⧸ H.subgroupOf Γ
  let rep : T → Γ := Quotient.out
  refine (finite_range (fun q : T => (rep q).val.l.mulVec v)).subset ?_
  rintro _ ⟨g,hg,rfl⟩
  let t : Γ := ⟨g,hg⟩
  let q : T := QuotientGroup.mk t
  have he : (rep q)⁻¹ * t ∈ H.subgroupOf Γ := QuotientGroup.eq.mp (Quotient.out_eq q)
  have hf : ((rep q).val⁻¹ * g).l.mulVec v = v := hh he
  refine ⟨q,?_⟩
  have h := congrArg (rep q).val.l.mulVec hf
  simpa only [mulVec_mulVec,← RationalChange.mul_l,mul_inv_cancel_left] using h.symm

namespace MonodromySplit

variable [IrreducibleSpace X] {hs : M.Smooth} (D : V.MonodromySplit hs z)

theorem unipotent_fixes_invisible {e : RationalChange D.s} (he : e ∈ D.moving.variation.monodromyGroup z)
    (hn : IsNilpotent (e.l-1)) {x : Vec D.s} (hx : x ∈ D.invisible) : e.l.mulVec x = x := by
  let W := D.moving.variation
  let N := e.l-1
  have ha (u : Vec D.s) : N.mulVec u = e.l.mulVec u - u := by rw [sub_mulVec,one_mulVec]
  have hQ (u v : Vec D.s) : pairing (W.Q z) (e.l.mulVec u) (e.l.mulVec v) = pairing (W.Q z) u v := by
    obtain ⟨γ,rfl⟩ := he
    exact W.transportChange_isometry γ _ _
  have step (u : Vec D.s) (hu : N.mulVec u ∈ D.invisible) (h : e.l.mulVec (N.mulVec u) = N.mulVec u) :
      e.l.mulVec u = u := by
    let v := N.mulVec u
    have hv : e.l.mulVec (star v) = star v := by rw [← e.star_mulVec_l,h]
    have hq : pairing (W.Q z) v (star v) = 0 := by
      have hk := hQ u (star v)
      rw [hv] at hk
      change pairing (W.Q z) (N.mulVec u) (star v) = 0
      rw [ha,pairing_eq_dotProduct,sub_dotProduct,← pairing_eq_dotProduct,← pairing_eq_dotProduct,hk,sub_self]
    by_contra hne
    have hv' : v ≠ 0 := by rw [show v = _ from ha u]; exact sub_ne_zero.mpr hne
    have hp := (W.polarized z z (W.covers z)).positive 0 v (D.flatIdeal_piece_zero hu) hv'
    rw [hq,mul_zero,Complex.zero_re] at hp
    exact lt_irrefl _ hp
  have h (k : ℕ) (u : Vec D.s) (hu : u ∈ D.invisible) (h : (N^k).mulVec u = 0) :
      e.l.mulVec u = u := by
    induction k generalizing u with
    | zero =>
      rw [pow_zero,one_mulVec] at h
      rw [h,mulVec_zero]
    | succ k ih =>
      rw [pow_succ,← mulVec_mulVec] at h
      have hv : N.mulVec u ∈ D.invisible := by
        rw [ha]
        exact D.invisible.sub_mem (D.monodromy_invisible he hu) hu
      exact step u hv (ih _ hv h)
  obtain ⟨k,hk⟩ := hn
  exact h k x hx (by rw [hk,zero_mulVec])

theorem flatIdeal_eq_bot_of_unipotents {S : Set (RationalChange D.s)}
    (hS : S ⊆ D.moving.variation.monodromyGroup z) (hn : ∀ e ∈ S, IsNilpotent (e.l-1))
    (hi : (Subgroup.closure S).relIndex (D.moving.variation.monodromyGroup z) ≠ 0) :
    D.flatIdeal = ⊥ := by
  apply D.invisible_eq_bot_iff.mp
  refine bot_unique fun x hx => D.noMonodromyInvariants.eq_zero (finiteOrbit_of_finiteIndex ?_ hi)
  apply (Subgroup.closure_le _).mpr
  exact fun e he => D.unipotent_fixes_invisible (hS he) (hn e he) hx

end MonodromySplit
end Variation
end
end ZilberPink.Coordinates
