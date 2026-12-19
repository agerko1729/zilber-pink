import ZilberPink.ACLValues
import ZilberPink.ACKFiber

/-!
# Finite fibers on the auxiliary curve

In period dimension one, a saturated set has finite image
exactly when its inverse image on the curve is finite.
-/

namespace ZilberPink.Coordinates.Variation

open Set

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (hs : M.Smooth) {z : X} {Γ : Subgroup (RationalChange r)}
    (hΓ : V.monodromyGroup z ≤ Γ) (hl : V.DomainLevel hs z Γ)

include hl

theorem finite_chosen_fiber_on_curve (hp : V.data.p (whole X) = 1) (A : M.SurjectiveCurve)
    (b : FlagQuotient V.label Γ) : ((V.chosenPeriodMap hΓ ∘ A.f) ⁻¹' {b}).Finite := by
  by_cases he : b ∈ range (V.chosenPeriodMap hΓ ∘ A.f)
  · obtain ⟨t,rfl⟩ := he
    have hr : V.data.p (A.regular.imageClosure (whole A.C.X)) ≠ 0 := by
      rw [V.period_surjectiveCurve_full hs A hp.le,hp]
      exact one_ne_zero
    apply (V.finite_curve_fiber hs hΓ hl A.proj A.regular hr
      (V.hodgePeriodMap hΓ hs (M.point (A.f t)))).subset
    exact fun y hy => (V.hodgePeriodMap_eq_iff hs hΓ (A.f y) (A.f t)).mpr hy
  exact finite_empty.subset fun y hy => (he ⟨y,hy⟩).elim

theorem finite_curve_of_chosen (hp : V.data.p (whole X) = 1) (A : M.SurjectiveCurve)
    {S : Set X} (h : (V.chosenPeriodMap hΓ '' S).Finite) : (A.f ⁻¹' S).Finite := by
  apply (h.biUnion (fun b _ => V.finite_chosen_fiber_on_curve hs hΓ hl hp A b)).subset
  exact fun y hy => mem_iUnion₂.mpr ⟨_,mem_image_of_mem _ hy,rfl⟩

theorem finite_exceptional_periods_iff_curve (hp : V.data.p (whole X) = 1) (A : M.SurjectiveCurve) :
    (V.chosenPeriodMap hΓ '' V.exceptionalPoints).Finite ↔
      (optima (V.pullback A.regular).data.e univ).Finite :=
  ⟨fun h => (V.finite_exceptional_preimage_iff hs A hp.le).mp (V.finite_curve_of_chosen hs hΓ hl hp A h),
    V.finite_exceptional_periods_of_curve hs hΓ hl hp.le A⟩

end ZilberPink.Coordinates.Variation
