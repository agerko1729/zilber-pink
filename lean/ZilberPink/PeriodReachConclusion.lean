import ZilberPink.FiniteUnion
import ZilberPink.PeriodReachAnalytic
import ZilberPink.ExactDomain

/-!
# Finite atypical union at full orbit rank over any smooth base
-/

namespace ZilberPink.Coordinates.Variation

open Function Set Filter
open scoped Topology
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
  {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
  {Γ : Subgroup (RationalChange r)}

variable [IrreducibleSpace X] {V : Variation M r} {x z : X}

open ArcResolution DomainQuotient ComplexGerms
variable (V : Variation M r) (hs : M.Smooth) (hΓ : V.monodromyGroup z ≤ Γ)
  (hl : V.DomainLevel hs z Γ)
  {b : DomainQuotient Γ (V.hodgeDomain z)} {d k : ℕ}

include hl

theorem domainGeometry_iff_singular : V.DomainGeometry hΓ ↔
    IsClosed (V.chosenPeriodMap hΓ ⁻¹' V.hodgeSingular hΓ) := by
  rw [DomainGeometry,and_iff_left (V.singular_preimage_proper hs hΓ hl),
    and_iff_right (V.closedTransported hs)]

theorem domainConclusion_full (hp : V.data.p (whole X) = V.data.a (whole X)) :
    V.chosenImageNumerical hΓ = ∅ ∧
      locus (V.chosenCombined hΓ (V.hodgeSingular hΓ)) = V.chosenPeriodMap hΓ ⁻¹' V.hodgeSingular hΓ ∧
      V.ChosenConclusion hΓ (V.hodgeSingular hΓ) := by
  have hd := V.full_domainPeriodImage_closure_of_analytic hs hΓ hl
    (V.analyticPeriodClosure hs hΓ hl).1 hp
  apply V.fullConclusion_of_special_singular hs hΓ hl hd hp
  obtain ⟨P⟩ := V.exists_integralPresentation hs hΓ hl
  let W := P.lattice.variation hs
  let hΓ' := P.lattice.monodromyGroup_le hs hΓ
  rw [P.preimage_eq hΓ, ← P.lattice.data_eq hs]
  exact W.special_singular_of_dense hs hΓ' (P.domainLevel hl) (P.dense_image hΓ hd)
    P.isometry P.integral (W.isClosed_periodStabilizerCount_of_components hΓ' P.isometry P.integral hs
      ((W.tensorVariation 2 1).hasBoundedComponents hs rfl))

theorem domainGeometry_full (hp : V.data.p (whole X) = V.data.a (whole X)) :
    V.DomainGeometry hΓ := by
  apply (V.domainGeometry_iff_singular hs hΓ hl).mpr
  obtain ⟨_,he,h⟩ := V.domainConclusion_full hs hΓ hl hp
  rw [← he]
  exact h.2.1.2.2

theorem finiteUnion_full (hp : V.data.p (whole X) = V.data.a (whole X)) :
    FiniteUnion (V.chosenCombined hΓ (V.hodgeSingular hΓ)) :=
  (V.domainConclusion_full hs hΓ hl hp).2.2.2.1.finiteUnion
end
end ZilberPink.Coordinates.Variation
