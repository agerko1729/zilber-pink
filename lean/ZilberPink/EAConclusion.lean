import ZilberPink.EAFinite
import ZilberPink.AACover

/-!
# A sufficient arithmetic hypothesis on the moving part

The decomposition and the transfer through the fixed
summand are proved. The geometric realization with its
arithmetic finiteness estimate remains open, as does the
boundary geometry on noncompact bases.
-/

namespace ZilberPink.Coordinates

/-- Only one choice of reference point and one decomposition
are required. A different splitting available only on a cover
can also be used. The split on the original base exists
unconditionally. -/
def MovingInputs : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [IrreducibleSpace X] (n : ℕ)
    (M : ProjectiveModel X n) (hs : M.Smooth) (r : ℕ) (V : Variation M r),
    4 ≤ r → 0 < V.data.p (whole X) → 2 ≤ V.data.a (whole X) →
    (M.ClassicallyCompact → V.data.p (whole X) < V.data.a (whole X)) →
      (∃ (z : X) (D : V.DerivedSplit hs z), D.ArithmeticMoving) ∨
        ∃ (D : V.AdjointCover) (R : D.moving.weighted.MovingRealization), R.B.ArithmeticJointFinite R.W

/-- The geometry of tensor transport and of the closure in
the original quotient. Only integral levels are needed. -/
def NoncompactGeometry : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [IrreducibleSpace X] (n : ℕ)
    (M : ProjectiveModel X n) (hs : M.Smooth) (r : ℕ) (V : Variation M r),
    4 ≤ r → 0 < V.data.p (whole X) → 2 ≤ V.data.a (whole X) → ¬ M.ClassicallyCompact →
      ∀ (z : X) (Γ : Subgroup (RationalChange r)) (hΓ : V.monodromyGroup z ≤ Γ),
        V.ArithmeticLevel hs z Γ →
        (∀ e ∈ Γ, ∀ v u, pairing (V.Q z) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q z) v u) →
        (∀ e ∈ Γ, e.integral) → V.DomainGeometry hΓ

theorem arithmeticFiniteness_of_moving (hm : MovingInputs) (hg : NoncompactGeometry) :
    ArithmeticFiniteness := by
  apply arithmeticFiniteness_iff_integral.mpr
  intro X _ _ n M hs r V z Γ hΓ hl hQ hI hr hp ha hk
  have hf : V.FiniteOptima := by
    rcases hm X n M hs r V hr hp ha hk with ⟨_, D, hd⟩ | ⟨D, R, hd⟩
    · exact D.finiteOptima hd
    · exact D.finite_of_realization hs R hd
  rw [← V.hodgeSingular_eq hΓ hQ (V.normalizes_of_preserves_domain hs z hl.1) hs]
  refine V.domainConclusion_of_finiteOptima hs hΓ ?_ hf
  by_cases hc : M.ClassicallyCompact
  · exact V.domainGeometry_compact hs hΓ hl.domain hc
  · exact hg X n M hs r V hr hp ha hc z Γ hΓ hl hQ hI

end ZilberPink.Coordinates
