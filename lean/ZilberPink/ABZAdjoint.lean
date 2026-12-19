import ZilberPink.ABZMoving
import ZilberPink.MRConclusion

/-!
# A realization criterion for the moving adjoint alone

Proposition 7.1 of the manuscript concerns the moving Lie
algebra with its adjoint system. Equality of Lie algebras
would not justify realizing every full-Lie representation.
In particular, the latter can detect a finite center.

The first theorem uses Hodge representations. The last
two use the separate comparison of loop matrices on
a finite cover.
-/

namespace ZilberPink.Coordinates

/-- The condition is imposed on the moving adjoint. The
realization may use several pullbacks of one ambient system. -/
def AdjointPowerRealizations : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [IrreducibleSpace X] (n : ℕ)
    (M : ProjectiveModel X n) (hs : M.Smooth) (r : ℕ) (V : Variation M r),
    4 ≤ r → 0 < V.data.p (whole X) → 2 ≤ V.data.a (whole X) →
    (M.ClassicallyCompact → V.data.p (whole X) < V.data.a (whole X)) →
    ∃ (z : X) (D : V.MonodromySplit hs z),
      2 ≤ D.moving.variation.data.a (whole X) →
        ∃ R : D.moving.weighted.RepresentedOnCover, R.B.OrdinaryPowerFinite R.W

theorem arithmeticFiniteness_of_adjointPowers (hr : AdjointPowerRealizations) (hg : NoncompactGeometry) :
    ArithmeticFiniteness := by
  apply arithmeticFiniteness_iff_integral.mpr
  intro X _ _ n M hs r V z Γ hΓ hl hQ hI hk hp hd hc
  rw [← V.hodgeSingular_eq hΓ hQ (V.normalizes_of_preserves_domain hs z hl.1) hs]
  obtain ⟨x,D,h⟩ := hr X n M hs r V hk hp hd hc
  have hf : V.FiniteOptima := by
    by_cases ha : D.moving.variation.data.a (whole X) ≤ 1
    · exact V.finiteOptima_of_orbitSpread (D.spread ha)
    obtain ⟨R,hR⟩ := h (by omega)
    exact D.finite_of_representation R ((R.B.arithmeticJointFinite_iff_powers R.W R.stable).mpr hR)
  refine V.domainConclusion_of_finiteOptima hs hΓ ?_ hf
  by_cases h : M.ClassicallyCompact
  · exact V.domainGeometry_compact hs hΓ hl.domain h
  · exact hg X n M hs r V hk hp hd h z Γ hΓ hl hQ hI

theorem arithmeticFiniteness_of_loopPowers
    (hr : RealizesMoving (fun B W => B.OrdinaryPowerFinite W)) (hg : NoncompactGeometry) :
    ArithmeticFiniteness :=
  arithmeticFiniteness_of_loopRealizations _ hr
    (fun B W hB h => (B.arithmeticJointFinite_iff_powers W hB).mpr h) hg

theorem arithmeticFiniteness_of_measuredLoops
    (hr : RealizesMoving (fun B W => B.MeasuredPowers W)) (hg : NoncompactGeometry) :
    ArithmeticFiniteness := by
  apply arithmeticFiniteness_of_loopPowers _ hg
  intro X _ _ n M hs r V hk hp hd hc hm
  obtain ⟨R,h⟩ := hr X n M hs r V hk hp hd hc hm
  exact ⟨R,fun i A hA => (h.descend R.stable i A hA).1⟩

end ZilberPink.Coordinates
