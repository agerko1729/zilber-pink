import ZilberPink.AtypicalLocusComparison
import ZilberPink.ADHGeometry

/-!
# Remaining hypotheses in the general atypical-locus problem

For the boundary geometry it suffices to consider period dimension
at least two. The arithmetic comparison is still required in period
dimension one, including for exceptional points on curves.
-/

namespace ZilberPink.Coordinates

/-- Boundary geometry at integral levels in higher period dimension. -/
def HigherPeriodGeometry : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [IrreducibleSpace X] (n : ℕ)
    (M : ProjectiveModel X n) (hs : M.Smooth) (r : ℕ) (V : Variation M r),
    4 ≤ r → 2 ≤ V.data.p (whole X) → 2 ≤ V.data.a (whole X) → ¬ M.ClassicallyCompact →
      ∀ (z : X) (Γ : Subgroup (RationalChange r)) (hΓ : V.monodromyGroup z ≤ Γ),
        V.ArithmeticLevel hs z Γ →
        (∀ e ∈ Γ, ∀ v u, pairing (V.Q z) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q z) v u) →
        (∀ e ∈ Γ, e.integral) → V.DomainGeometry hΓ

theorem noncompactGeometry_iff_higher : NoncompactGeometry ↔ HigherPeriodGeometry := by
  constructor
  · intro hg X _ _ n M hs r V hr hp ha hc
    exact hg X n M hs r V hr (by omega) ha hc
  intro hg X _ _ n M hs r V hr hp ha hc z Γ hΓ hl hQ hI
  by_cases hh : V.data.p (whole X) ≤ 1
  · exact V.domainGeometry_one hs hΓ hl.domain hh
  exact hg X n M hs r V hr (by omega) ha hc z Γ hΓ hl hQ hI

theorem arithmeticFiniteness_of_comparison_and_higher_geometry
    (hr : RealizesMoving (fun B W => B.ComparedPowers W)) (hg : HigherPeriodGeometry) :
    ArithmeticFiniteness :=
  arithmeticFiniteness_of_comparedLoops hr (noncompactGeometry_iff_higher.mpr hg)

theorem atypicalLocus_of_comparison_and_higher_geometry
    (hr : RealizesMoving (fun B W => B.ComparedPowers W)) (hg : HigherPeriodGeometry) :
    AtypicalLocusConjecture :=
  (arithmeticFiniteness_of_comparison_and_higher_geometry hr hg).atypicalLocus

theorem atypicalLocus_of_adjoint_and_higher_geometry
    (hr : AdjointPowerRealizations) (hg : HigherPeriodGeometry) :
    AtypicalLocusConjecture :=
  atypicalLocus_of_adjointPowers hr (noncompactGeometry_iff_higher.mpr hg)

end ZilberPink.Coordinates
