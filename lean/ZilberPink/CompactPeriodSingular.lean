import ZilberPink.ArcRegularity
import ZilberPink.CompactPeriodCurve
import ZilberPink.CompactQuotientCurve
import ZilberPink.CompactRegularPeriod
import ZilberPink.FinitePeriodPreimage

/-!
# Singularity of the period image on a compact base

There is an attained regular period in every rank. When the
period dimension is at most one, there are finitely many
singular values, with a proper Zariski closed preimage.
Only the numerical finiteness question remains in this case.
-/

namespace ZilberPink.Coordinates.Variation

open ComplexGerms Filter Set PolarizedQuotient
open scoped Topology Matrix.Norms.Elementwise

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r) {z : X}
    {Γ : Subgroup (RationalChange r)} (hΓ : V.monodromyGroup z ≤ Γ)
    (hQ : ∀ e ∈ Γ, ∀ v u, pairing (V.Q z) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q z) v u)
    (hI : ∀ e ∈ Γ, e.integral)
    (hs : M.Smooth) (hk : M.ClassicallyCompact)

include hQ hI hs hk

/-- Properness in arbitrary period dimension, with no image model. -/
theorem periodSingular_preimage_ne_univ_compact :
    V.chosenPeriodMap hΓ ⁻¹' V.periodSingular hΓ ≠ univ := by
  let A := V.polarizedPeriodImage hΓ (whole X)
  have hz : V.polarizedPeriodMap hΓ (M.point z) ∈ A :=
    ⟨z, mem_univ z, (V.forget_polarizedPeriodMap hΓ (M.point z)).symm⟩
  obtain ⟨B, hB⟩ := Quotient.exists_rep (V.polarizedPeriodMap hΓ (M.point z))
  change PolarizedQuotient.mk Γ B = V.polarizedPeriodMap hΓ (M.point z) at hB
  have hm : PolarizedQuotient.mk Γ B ∈ A := hB.symm ▸ hz
  obtain ⟨C, _, ⟨x, _, hx⟩, _, k, _, hr⟩ :=
    V.exists_regular_lifted_period hΓ hs hk hQ hI isOpen_univ ⟨B, mem_univ _, hm⟩
  intro he
  have h : x ∈ V.chosenPeriodMap hΓ ⁻¹' V.periodSingular hΓ := he.symm ▸ mem_univ x
  rw [mem_preimage, hx, periodSingular, (forget_injective Γ).mem_set_image,
    (V.isClosed_polarizedPeriodImage hΓ hs hk hQ hI (whole X)).closure_eq] at h
  exact h.2 ⟨k, hr⟩

variable (hp : V.data.p (whole X) ≤ 1)

include hp

theorem zerosAt_compact_period_curve (C : polarizedFrames V.weight V.label (V.Q z)) :
    ZerosAt (slicePreimage Γ C univ (V.polarizedPeriodImage hΓ (whole X))) 1 := by
  obtain ⟨ι, hi, c, ha, h₀, he⟩ := V.exists_compact_period_arcs hΓ hQ hI C hs hk hp
  exact zerosAt_of_arcs ha h₀ he

private theorem finite_irregular_compact_period_curve :
    {y ∈ V.polarizedPeriodImage hΓ (whole X) |
      ¬ ∃ k, RegularQuotient (V.polarizedPeriodImage hΓ (whole X)) y k}.Finite := by
  apply finite_irregular_of_slice hQ hI (V.isCompact_polarizedPeriodImage hΓ hs hk (whole X))
  intro C _
  obtain ⟨ι, hi, c, ha, h₀, he⟩ := V.exists_compact_period_arcs hΓ hQ hI C hs hk hp
  exact regularAt_of_arcs ha h₀ he

/-- Finitely many values in the chosen quotient, with no torsion hypothesis. -/
theorem finite_periodSingular_compact_curve : (V.periodSingular hΓ).Finite := by
  rw [periodSingular, (V.isClosed_polarizedPeriodImage hΓ hs hk hQ hI (whole X)).closure_eq]
  exact (V.finite_irregular_compact_period_curve hΓ hQ hI hs hk hp).image _

theorem isClosed_periodSingular_preimage_compact_curve :
    IsClosed (V.chosenPeriodMap hΓ ⁻¹' V.periodSingular hΓ) := by
  rw [periodSingular, (V.isClosed_polarizedPeriodImage hΓ hs hk hQ hI (whole X)).closure_eq]
  exact V.isClosed_period_preimage_finite hΓ hQ hI hs hk.projective
    (V.finite_irregular_compact_period_curve hΓ hQ hI hs hk hp)

/-- The lattice rank and the dimension of the compact smooth
base are unrestricted. The numerical premise can be difficult. -/
theorem periodConclusion_iff_numerical_compact_curve :
    V.ChosenConclusion hΓ (V.periodSingular hΓ) ↔ FiniteLocus (V.chosenImageNumerical hΓ) :=
  V.chosenConclusion_iff_numerical_of_period_le_one hΓ hs hp
    (V.isClosed_periodSingular_preimage_compact_curve hΓ hQ hI hs hk hp)
    (V.periodSingular_preimage_ne_univ_compact hΓ hQ hI hs hk)

theorem periodConclusion_compact_curve_of_spread (ha : V.OrbitSpreadLE univ 1) :
    V.ChosenConclusion hΓ (V.periodSingular hΓ) :=
  V.chosenConclusion_of_period_and_spread hΓ hs hp ha
    (V.isClosed_periodSingular_preimage_compact_curve hΓ hQ hI hs hk hp)
    (V.periodSingular_preimage_ne_univ_compact hΓ hQ hI hs hk)

end ZilberPink.Coordinates.Variation