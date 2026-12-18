import ZilberPink.DomainFiniteness
import ZilberPink.ExceptionalPeriods

/-!
# Individual fibers and exceptional periods at rational level

On a compact base, fibers of the period map in the original
domain quotient are algebraic. In period dimension one the
finiteness problem counts exceptional values in this quotient.
-/

namespace ZilberPink.Coordinates.Variation

open Set

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n r : ℕ} {M : ProjectiveModel X n} (V : Variation M r) (hs : M.Smooth)
    {z : X} {Γ : Subgroup (RationalChange r)} (hΓ : V.monodromyGroup z ≤ Γ)

theorem hodgePeriodMap_eq_iff (x y : X) :
    V.hodgePeriodMap hΓ hs (M.point x) = V.hodgePeriodMap hΓ hs (M.point y) ↔
      V.chosenPeriodMap hΓ x = V.chosenPeriodMap hΓ y := by
  rw [← Subtype.val_inj]
  change V.polarizedPeriodMap hΓ (M.point x) = V.polarizedPeriodMap hΓ (M.point y) ↔ _
  rw [← (PolarizedQuotient.forget_injective Γ).eq_iff, V.forget_polarizedPeriodMap,
    V.forget_polarizedPeriodMap, M.value_point, M.value_point]

variable (hl : V.DomainLevel hs z Γ) (hk : M.ClassicallyCompact)
include hs hl hk

theorem isClosed_domain_fiber_compact (x : X) :
    IsClosed (V.chosenPeriodMap hΓ ⁻¹' {V.chosenPeriodMap hΓ x}) := by
  obtain ⟨P⟩ := V.exists_integralPresentation hs hΓ hl
  let W := P.lattice.variation hs
  let hΓ' := P.lattice.monodromyGroup_le hs hΓ
  have he : V.chosenPeriodMap hΓ ⁻¹' {V.chosenPeriodMap hΓ x} =
      W.chosenPeriodMap hΓ' ⁻¹' {W.chosenPeriodMap hΓ' x} := by
    ext y
    simp only [mem_preimage, mem_singleton_iff]
    rw [← V.hodgePeriodMap_eq_iff hs, ← W.hodgePeriodMap_eq_iff hs, ← P.identification.homeo.injective.eq_iff,
      P.periodMap_eq hΓ, P.periodMap_eq hΓ]
  rw [he]
  exact W.isClosed_chosen_fiber_compact hΓ' P.isometry P.integral hs hk x

theorem isClosed_domainSingular_preimage_compact_curve (hp : V.data.p (whole X) ≤ 1) :
    IsClosed (V.chosenPeriodMap hΓ ⁻¹' V.hodgeSingular hΓ) := by
  obtain ⟨P⟩ := V.exists_integralPresentation hs hΓ hl
  let W := P.lattice.variation hs
  rw [P.preimage_eq hΓ, W.hodgeSingular_eq _ P.isometry P.normalizes hs]
  apply W.isClosed_periodSingular_preimage_compact_curve _ P.isometry P.integral hs hk
  rwa [P.lattice.data_eq hs]

theorem domainConclusion_iff_numerical_compact_curve (hp : V.data.p (whole X) ≤ 1) :
    V.ChosenConclusion hΓ (V.hodgeSingular hΓ) ↔ FiniteLocus (V.chosenImageNumerical hΓ) :=
  V.chosenConclusion_iff_numerical_of_period_le_one hΓ hs hp
    (V.isClosed_domainSingular_preimage_compact_curve hs hΓ hl hk hp)
    (V.domainSingular_preimage_ne_univ_compact hs hΓ hl hk)

theorem domainConclusion_iff_exceptional_periods_compact (hp : V.data.p (whole X) = 1) :
    V.ChosenConclusion hΓ (V.hodgeSingular hΓ) ↔
      (V.chosenPeriodMap hΓ '' {x | V.pointOrbitRank x + 2 ≤ V.data.a (whole X)}).Finite :=
  (V.domainConclusion_iff_numerical_compact_curve hs hΓ hl hk hp.le).trans
    (V.finite_numerical_iff_exceptional_periods hΓ hs hp
      (fun x _ => V.isClosed_domain_fiber_compact hs hΓ hl hk x))

end ZilberPink.Coordinates.Variation
