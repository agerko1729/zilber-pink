import ZilberPink.AAOBudget
import ZilberPink.AAPProjection

/-!
# A separated representative of the exact affine low locus

The representative need not be close to the original center.
One exponent and one sequence work for all low tests.
-/

namespace ZilberPink.Precision.Locus.MaximalSystem

open Filter Coordinates MvPolynomial Separation

variable {n : ℕ} {L : Ultrafilter ℕ} {w : ℕ → ℕ} {z : ℕ → Vec n}

theorem exists_separated_lift (N : MaximalSystem L w z) (hw : Tendsto w (L : Filter ℕ) atTop) :
    ∃ (y : ℕ → Vec n) (C : ℕ), (∀ᶠ a in (L : Filter ℕ), y a ∈ PrimeChart.locus (N.prime a)) ∧
      ∀ (q : ℕ → JetRing n), LowHeight L w q → ∀ᶠ a in (L : Filter ℕ),
        ‖eval (y a) (q a)‖ ≤ Real.exp ((w a : ℝ)^C) ∧
        (eval (z a) (q a) ≠ 0 → Real.exp (-((w a : ℝ)^C)) ≤ ‖eval (y a) (q a)‖) := by
  obtain ⟨j,hj,hr⟩ := N.exists_low_projection hw
  obtain ⟨y,c,hy,h⟩ := exists_separated_fiber N.prime hw j hj hr
  refine ⟨y,c,hy,fun q hq => ?_⟩
  filter_upwards [h q hq] with a ha
  exact ⟨ha.1,fun hn => ha.2 (fun he => hn ((N.chart a).center_mem _ he))⟩

end ZilberPink.Precision.Locus.MaximalSystem
