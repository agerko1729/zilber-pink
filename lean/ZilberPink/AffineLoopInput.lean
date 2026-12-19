import ZilberPink.AAANormalization
import ZilberPink.PeriodRationalConstructible

/-!
# A realization test for finite topological coverings on principal affine opens
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

/-- At least one component of the resulting constructible parameter set
    must project dominantly. Closedness of lifts is required for all sheets. -/
def AffineLoopRealization : Prop :=
  ∀ {n : ℕ} {p : PrimeChart.Pol n}, p ≠ 0 →
    ∀ {Ω : Type} [TopologicalSpace Ω] [T2Space Ω]
      {π : Ω → {x : Vec n // MvPolynomial.eval x p ≠ 0}},
      IsCoveringMap π → (∀ x, (π ⁻¹' {x}).Finite) →
        ∃ (k : ℕ) (S : Set (Vec k)) (f : Fin n → Fin k),
          AffineTest.Test S ∧ (∀ x ∈ S, MvPolynomial.eval (x ∘ f) p ≠ 0) ∧
          ¬ IsMeagre ((fun x => x ∘ f) '' S) ∧
          ∀ (x : S) (γ : Path x x) (τ : unitInterval → Ω), Continuous τ →
            (∀ t, (π (τ t)).val = (γ t).val ∘ f) → τ 1 = τ 0

end
end ZilberPink.Coordinates
