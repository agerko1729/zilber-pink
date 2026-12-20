import ZilberPink.PairLossFinite
import ZilberPink.PointExcessSets

/-!
# A bound in terms of period rank

Finiteness needs only be tested on irreducible inputs
where the full sum has maximal possible period rank.
The source dimension on such inputs is at most the
generic period rank on the original base.
-/

namespace ZilberPink.Coordinates.PairLoss

open WeightedVariation Set
noncomputable section
variable {B : ModelObj} {w : ℤ}
variable (L : List (WeightedVariation B.M w))

theorem finiteOptima_iff_relative_drops : (sum L).V.FiniteOptima ↔
    ∀ Y : Subvariety B.X, (sum L).V.data.p Y = sdim Y → ∀ K : List (WeightedVariation B.M w),
      K ⊆ L → K.length ≤ 2 * ((sdim Y).toNat + 1) → (sum K).V.BoundsDrops Y := by
  have hh (Y : Subvariety B.X) := boundsDrops_iff L (Y:=Y) ((sdim Y).toNat + 1) (by omega)
  refine ⟨fun h Y _ => (hh Y).mp (Variation.boundsDrops_of_finite (h _ Y.isClosed)),fun h => ?_⟩
  apply PointExcess.finite_of_not_dense
  intro Y hy he
  obtain ⟨D,hD,hn,hb⟩ := (hh Y).mpr (h Y hy)
  apply hn.not_ge (he.trans (closure_minimal ?_ hD))
  rintro x ⟨hx,_,ht⟩
  exact hb (point x) (singleton_subset_iff.mpr hx) (by rw [(sum L).V.source_defect_point]; omega) rfl

theorem finiteOptima_iff_period (n : ℕ) (hp : (sum L).V.data.p (whole B.X) < n) :
    (sum L).V.FiniteOptima ↔ ∀ K : List (WeightedVariation B.M w), K ⊆ L → K.length ≤ 2 * n → (sum K).V.FiniteOptima := by
  constructor
  · intro h K hk _
    letI := B.M.noetherian
    apply NonDenseDrops.finite_optima
    intro Y
    obtain ⟨D,hD,hn,hd⟩ := Variation.boundsDrops_of_finite (h _ Y.isClosed)
    exact ⟨D,hD,hn,fun Z hZ he => hd Z hZ (drop_of_subset L hk hZ he)⟩
  intro h
  apply (finiteOptima_iff_relative_drops L).mpr
  intro Y hy K hk hn
  have hm := (sum L).V.period_mono (le_whole Y)
  have h₀ : 0 ≤ sdim Y := Int.natCast_nonneg _
  exact Variation.boundsDrops_of_finite (h K hk (by omega) _ Y.isClosed)

end
end ZilberPink.Coordinates.PairLoss
