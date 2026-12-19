import ZilberPink.ImmersiveJets
import ZilberPink.PeriodFrozenDrop
import ZilberPink.MOFull

/-!
# The general conjecture is equivalent to an open orbit bound for moving systems with frozen fibers
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

/-- The lists record fibers of the *same* variation. The open
set may depend on the list. The full Lie condition is on the
moving system before any frozen summands are added. -/
def MovingGenericBound : Prop :=
  ∀ (B : ModelObj) (W : WeightedVariation B.M 0) (z : B.X),
    (∀ x, Nonempty (FaithfulSpread B x)) → W.V.FullMonodromyLie B.smooth z →
    4 ≤ W.r → 0 < W.V.data.p (whole B.X) → W.V.data.p (whole B.X) = sdim (whole B.X) →
    W.V.data.p (whole B.X) < W.V.data.a (whole B.X) →
    ∀ L : List B.X, (W.withFrozen L).V.OpenOrbitBound

theorem ImmersiveNonDensity.of_moving
    (h : ∀ (B : ModelObj) (r : ℕ) (V : Variation B.M r) (z : B.X) (D : V.MonodromySplit B.smooth z),
      (∀ x, Nonempty (FaithfulSpread B x)) → 4 ≤ D.s →
      0 < D.moving.variation.data.p (whole B.X) →
      D.moving.variation.data.p (whole B.X) = sdim (whole B.X) →
      D.moving.variation.data.p (whole B.X) < D.moving.variation.data.a (whole B.X) →
      V.OpenOrbitBound) : ImmersiveNonDensity := by
  intro B r V hf hp he _ _ hm
  obtain ⟨z⟩ := (inferInstance : Nonempty B.X)
  obtain ⟨D⟩ := V.exists_monodromySplit_smooth B.smooth z
  by_cases ha : V.data.p (whole B.X) < D.moving.variation.data.a (whole B.X)
  swap
  · have hh := D.numerical_empty_of_full_moving (le_of_not_gt ha)
    simpa [hh,locus] using (Set.empty_ne_univ : (∅ : Set B.X) ≠ univ)
  have hr := h B r V z D hf (D.rank_eq.symm ▸ hm z)
  rw [D.moving_period] at hr
  exact (hr hp he ha).nondense he

theorem MovingGenericBound.immersive (h : MovingGenericBound) : ImmersiveNonDensity := by
  apply ImmersiveNonDensity.of_moving
  intro B r V z D hf hr hp he ha
  apply D.bound_of_samples
  exact fun L _ => h B D.moving.weighted z hf D.fullLie hr hp he ha L

/-- A reduction to weight zero with no separate assumption on the
arithmeticity of the fixed factor. Neither side is asserted. -/
theorem zilberPink_iff_moving_generic_bound : ZilberPinkConjecture ↔ MovingGenericBound := by
  refine ⟨fun h B W _ _ _ _ _ _ _ L => ?_,
    fun h => zilberPink_iff_immersive_nondensity.mpr h.immersive⟩
  exact Variation.openOrbitBound_of_numerical_nondense B.smooth
    (zilberPink_iff_numerical_nondensity.mp h B _ (W.withFrozen L).V)
end
end ZilberPink.Coordinates
