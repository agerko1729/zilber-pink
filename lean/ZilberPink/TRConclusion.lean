import ZilberPink.TRRealization
import ZilberPink.TRGroupProjection
import ZilberPink.TRGenericGroup

/-!
# Sufficient inputs using rational group representations

One local representation on the moving variation suffices
in place of a linear quotient. The arithmetic estimate and
the noncompact geometry remain hypotheses.
-/

namespace ZilberPink.Coordinates

/-- Both alternatives allow a further cover for realizing the moving part. -/
def RepresentedInputs : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [IrreducibleSpace X] (n : ℕ)
    (M : ProjectiveModel X n) (hs : M.Smooth) (r : ℕ) (V : Variation M r),
    4 ≤ r → 0 < V.data.p (whole X) → 2 ≤ V.data.a (whole X) →
    (M.ClassicallyCompact → V.data.p (whole X) < V.data.a (whole X)) →
      (∃ (z : X) (D : V.DerivedSplit hs z), D.RepresentedMoving) ∨
        ∃ (D : V.AdjointCover) (R : D.moving.weighted.RepresentedOnCover), R.B.ArithmeticJointFinite R.W

theorem MovingInputs.represented (h : MovingInputs) : RepresentedInputs := by
  intro X _ _ n M hs r V hr hp ha hk
  rcases h X n M hs r V hr hp ha hk with ⟨z, D, hd⟩ | ⟨D, R, hd⟩
  · refine Or.inl ⟨z, D, fun hr' hp' ha' => ?_⟩
    obtain ⟨R, he⟩ := hd hr' hp' ha'
    exact ⟨R.represented, he⟩
  · exact Or.inr ⟨D, R.represented, hd⟩

theorem arithmeticFiniteness_of_represented (hm : RepresentedInputs) (hg : NoncompactGeometry) :
    ArithmeticFiniteness := by
  apply arithmeticFiniteness_iff_integral.mpr
  intro X _ _ n M hs r V z Γ hΓ hl hQ hI hr hp ha hk
  have hf : V.FiniteOptima := by
    rcases hm X n M hs r V hr hp ha hk with ⟨_, D, hd⟩ | ⟨D, R, hd⟩
    · exact D.finiteOptima_of_represented hd
    · exact D.finite_of_representation hs R hd
  rw [← V.hodgeSingular_eq hΓ hQ (V.normalizes_of_preserves_domain hs z hl.1) hs]
  refine V.domainConclusion_of_finiteOptima hs hΓ ?_ hf
  by_cases hc : M.ClassicallyCompact
  · exact V.domainGeometry_compact hs hΓ hl.domain hc
  · exact hg X n M hs r V hr hp ha hc z Γ hΓ hl hQ hI

end ZilberPink.Coordinates
