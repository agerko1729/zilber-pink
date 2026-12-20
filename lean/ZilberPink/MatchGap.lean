import ZilberPink.PairLossRank
import ZilberPink.ShortPowerCriterion

/-!
# Conditional orbit dimensions and their behavior after adjoining a factor
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open PairGain WeightedVariation ModelObj
namespace ShortPower

variable {A B : ModelObj} {w : ℤ}

variable (U V T W : WeightedVariation A.M w) (x : A.X)

/-- Orbit dimension gained by adjoining the source fiber. -/
def gap : ℤ := (U.plus V).V.pointOrbitRank x - V.V.pointOrbitRank x

theorem gap_bounds : 0 ≤ gap U V x ∧ gap U V x ≤ U.V.pointOrbitRank x := by
  have h : restriction U V x ≤ U.V.pointLieSpace x :=
    fun X h => project_first U V x ((mem_left U V x X).mp h.2)
  unfold gap
  rw [rank_restriction]
  exact ⟨Filtered.rank_nonneg _ _,Filtered.rank_mono _ h⟩

theorem gap_le (h : restriction U V x ≤ restriction U T x) : gap U V x ≤ gap U T x := by
  unfold gap
  rw [rank_restriction,rank_restriction]
  exact Filtered.rank_mono _ h

/-- Nested ideals with the same filtered rank still give the
same rank after intersection with any other such ideal. -/
theorem gap_congr (h : restriction U V x ≤ restriction U T x) (he : gap U V x = gap U T x) :
    gap U (W.plus V) x = gap U (W.plus T) x := by
  have h₁ := gap_le U (W.plus V) (W.plus T) x (by
    rw [restriction_plus,restriction_plus]
    exact inf_le_inf_left _ h)
  have h₂ := Filtered.rank_mono (parabolicSpace U.V.label (U.V.H x x))
    (sup_le_sup_left h (restriction U W x))
  have h₃ := PairLoss.point_identity U W V x
  have h₄ := PairLoss.point_identity U W T x
  unfold gap at he h₁ ⊢
  omega

end ShortPower
end
end ZilberPink.Coordinates
