import ZilberPink.MatchGeneratedSum

/-!
# Optimal finiteness up to orbit dimension two from a comparison of the moving part
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open PairGain WeightedVariation ModelObj
namespace ShortPower

variable {A B : ModelObj} {w : ℤ}

variable {r : ℕ} {V : Variation A.M r} {E : WeightedVariation B.M 0}

/-- The extra factors may have arbitrary constant periods. The orbit
dimension bound is imposed on the original system. -/
theorem MovingMatch.finite_small (h : MovingMatch V E) (ha : V.data.a (whole A.X) ≤ 2)
    (hf : ∀ j : ℕ, (j:ℤ) ≤ 2 → (origin.joint B E j).V.FiniteOptima) : V.FiniteOptima := by
  obtain ⟨z,D,hm'⟩ := h
  let U := D.moving.variation
  by_cases hm : U.data.a (whole A.X) ≤ 1
  · exact V.finiteOptima_of_orbitSpread (D.spread hm)
  have hr : V.LocalHodgeRepresentation U := V.endSubsystem_representation A.smooth z D.moving
  have he : U.data.e = V.data.e := by
    funext Y
    have hi := hr.increment A.smooth (le_whole Y)
    have hj := hr.orbit_le Y
    change U.data.a Y - sdim Y = V.data.a Y - sdim Y
    omega
  have hv : U.FiniteOptima := hm'.finite_of_orbit fun j hj =>
    hf j (hj.trans ((hr.orbit_le (whole A.X)).trans ha))
  unfold Variation.FiniteOptima at hv ⊢
  rwa [he] at hv

end ShortPower
end
end ZilberPink.Coordinates
