import ZilberPink.SingularPairClosed
import ZilberPink.PeriodReachNumerical
import ZilberPink.BranchGeometry

/-!
# Algebraicity and properness of the singular inverse image at the chosen level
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

theorem isClosed_hodgeSingular_preimage : IsClosed (V.chosenPeriodMap hΓ ⁻¹' V.hodgeSingular hΓ) := by
  obtain ⟨R⟩ := V.exists_integralPresentation hs hΓ hl
  rw [R.preimage_eq hΓ]
  exact (R.lattice.variation hs).isClosed_hodgeSingular_preimage_integral hs
    (R.lattice.monodromyGroup_le hs hΓ) (R.domainLevel hl) R.isometry R.integral

/-- All three geometric inputs hold without a boundary presentation. -/
theorem domainGeometry : V.DomainGeometry hΓ :=
  (V.domainGeometry_iff_singular hs hΓ hl).mpr (V.isClosed_hodgeSingular_preimage hs hΓ hl)

theorem chosen_of_finiteOptima (hf : V.FiniteOptima) :
    V.ChosenConclusion hΓ (V.hodgeSingular hΓ) :=
  V.domainConclusion_of_finiteOptima hs hΓ (V.domainGeometry hs hΓ hl) hf
end
end ZilberPink.Coordinates.Variation
