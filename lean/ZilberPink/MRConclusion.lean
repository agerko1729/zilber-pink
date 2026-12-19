import ZilberPink.MRCover

/-!
# Three remaining inputs for the conjecture

Separate existence on a stable total space, the §8 arithmetic
estimate there, and boundary geometry on the original base.
The class of realizing weight-zero variations is a parameter.
-/

namespace ZilberPink.Coordinates

variable (P : (B : ModelObj) → WeightedVariation B.M 0 → Prop)

/-- A Betti realization suffices. The target of the loop comparison
is the moving adjoint pulled back from the original base. -/
def RealizesMoving : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [IrreducibleSpace X] (n : ℕ)
    (M : ProjectiveModel X n) (hs : M.Smooth) (r : ℕ) (V : Variation M r),
    4 ≤ r → 0 < V.data.p (whole X) → 2 ≤ V.data.a (whole X) →
    (M.ClassicallyCompact → V.data.p (whole X) < V.data.a (whole X)) →
    (∀ z, 4 ≤ V.monodromyDimension z) →
    ∃ R : V.MovingLoopRealization hs, P R.B R.W

def ArithmeticPowers : Prop :=
  ∀ (B : ModelObj) (W : WeightedVariation B.M 0),
    B.M.StableOverAlgebraics → P B W → B.ArithmeticJointFinite W

theorem arithmeticFiniteness_of_loopRealizations (hr : RealizesMoving P) (ha : ArithmeticPowers P)
    (hg : NoncompactGeometry) : ArithmeticFiniteness := by
  apply arithmeticFiniteness_iff_integral.mpr
  intro X _ _ n M hs r V z Γ hΓ hl hQ hI hk hp hd hc
  rw [← V.hodgeSingular_eq hΓ hQ (V.normalizes_of_preserves_domain hs z hl.1) hs]
  have hf : V.FiniteOptima := by
    by_cases h : ∀ x, 4 ≤ V.monodromyDimension x
    · obtain ⟨R, hR⟩ := hr X n M hs r V hk hp hd hc h
      exact R.finiteOptima (ha _ _ R.stable hR)
    push Not at h
    obtain ⟨x, hx⟩ := h
    exact V.finiteOptima_of_orbitSpread (V.spread_of_small_monodromy hs x (by omega))
  refine V.domainConclusion_of_finiteOptima hs hΓ ?_ hf
  by_cases h : M.ClassicallyCompact
  · exact V.domainGeometry_compact hs hΓ hl.domain h
  · exact hg X n M hs r V hk hp hd h z Γ hΓ hl hQ hI

end ZilberPink.Coordinates
