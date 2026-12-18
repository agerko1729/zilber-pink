import ZilberPink.DomainPolarization
import ZilberPink.HodgeStabilizer
import ZilberPink.IntegralGeneric
import Mathlib.GroupTheory.Commensurable

/-!
# A group acting on the domain and containing monodromy

Adjoin monodromy to all integral points of the generic group
preserving the domain. Both groups act by isometries and their
join is a finite extension of the integral domain group.
-/

namespace ZilberPink.Coordinates

variable {r : ℕ}

private noncomputable def integralIsometries (Q : Matrix (Fin r) (Fin r) ℚ) :
    Subgroup (RationalChange r) where
  carrier := {e | e.integral ∧ ∀ v u, pairing Q (e.l.mulVec v) (e.l.mulVec u) = pairing Q v u}
  one_mem' := by
    refine ⟨(rational_GL (r := r)).integralPoints.one_mem.1, ?_⟩
    simp
  mul_mem' he hf := by
    refine ⟨RationalChange.integral_comp he.1 hf.1, fun v u => ?_⟩
    rw [RationalChange.mul_l, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, he.2, hf.2]
  inv_mem' {e} he := by
    refine ⟨⟨he.1.2, he.1.1⟩, fun v u => ?_⟩
    rw [RationalChange.inv_l, ← he.2, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, e.lv,
      Matrix.one_mulVec, Matrix.one_mulVec]

namespace Variation

open DomainQuotient

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}
  (V : Variation M r) (hs : M.Smooth) (z : X)

/-- Integral points of the generic group preserving the chosen domain. -/
noncomputable def integralDomainGroup : Subgroup (RationalChange r) :=
  V.integralGenericGroup hs z ⊓ V.domainStabilizer z

theorem integralDomainGroup_isometry (e : RationalChange r) (he : e ∈ V.integralDomainGroup hs z) :
    ∀ v u, pairing (V.Q z) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q z) v u := by
  have hB := V.polarized z z (V.covers z)
  have hm : V.H z z ∈ frames (V.hodgeDomain z) :=
    ⟨⟨_, hB.mem_polarizedFrames⟩, (V.rational_genericGroup hs z).mem_real_orbit_self hB.basis, rfl⟩
  obtain ⟨C, _, hc⟩ := (he.2 _).mpr hm
  exact e.isometry_of_integral_similitude he.1.1 (V.genericGroup_le_similitudeGroup hs z he.1.2)
    hB ((e.polarized_pushPairing hB).of_mem_polarizedFrames (hc ▸ C.property))

theorem integralDomainGroup_relIndex {Γ : Subgroup (RationalChange r)}
    (hD : V.PreservesDomain z Γ) (hI : ∀ e ∈ Γ, e.integral)
    (hQ : ∀ e ∈ Γ, ∀ v u, pairing (V.Q z) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q z) v u) :
    (V.integralDomainGroup hs z).relIndex Γ ≠ 0 := by
  apply Subgroup.relIndex_inf_ne_zero
  · exact V.integralGenericGroup_relIndex hs z hI hQ (V.normalizes_of_preserves_domain hs z hD)
  · rw [Subgroup.relIndex_eq_one.mpr (V.preservesDomain_iff.mp hD)]
    exact one_ne_zero

theorem preservesDomain_sup_integralDomainGroup :
    V.PreservesDomain z (V.monodromyGroup z ⊔ V.integralDomainGroup hs z) :=
  V.preservesDomain_iff.mpr (sup_le (V.monodromy_le_domainStabilizer hs z) inf_le_right)

theorem integralDomainGroup_commensurable_sup :
    Subgroup.Commensurable (V.integralDomainGroup hs z) (V.monodromyGroup z ⊔ V.integralDomainGroup hs z) := by
  have h : V.monodromyGroup z ⊔ V.integralDomainGroup hs z ≤ integralIsometries (V.Q z) := by
    apply sup_le
    · rintro _ ⟨γ, rfl⟩
      exact ⟨V.transportChange_integral γ, V.transportChange_isometry γ⟩
    · exact fun e he => ⟨he.1.1, V.integralDomainGroup_isometry hs z e he⟩
  constructor
  · exact V.integralDomainGroup_relIndex hs z (V.preservesDomain_sup_integralDomainGroup hs z)
      (fun _ he => (h he).1) (fun _ he => (h he).2)
  · rw [Subgroup.relIndex_eq_one.mpr le_sup_right]
    exact one_ne_zero

theorem exists_commensurable_group :
    ∃ Γ : Subgroup (RationalChange r), V.monodromyGroup z ≤ Γ ∧ V.PreservesDomain z Γ ∧
      Subgroup.Commensurable (V.integralDomainGroup hs z) Γ :=
  ⟨_, le_sup_left, V.preservesDomain_sup_integralDomainGroup hs z, V.integralDomainGroup_commensurable_sup hs z⟩

end Variation
end ZilberPink.Coordinates
