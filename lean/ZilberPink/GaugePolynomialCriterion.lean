import ZilberPink.GaugePolynomialSampling
import ZilberPink.PlaneComparisonPresentation

/-!
# A finite system of polynomial equations equivalent to arithmetic filtered Lie descent
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace FilteredLine

open AffineLine PlaneVariation
variable {P : Finset ℂ} {r : ℕ} {V : Variation (model P) r} {z : Space P}
    (D : V.MonodromySplit (smooth P) z)

/-- Once a presentation and an independent conjugate are chosen,
this criterion involves polynomial equations of bounded degree.
It is valid also for systems with invisible complex Lie factors. -/
theorem arithmetic_iff_polynomial_test (hp : ∀ t ∈ P, IsAlgebraic ℚ t) :
    let a := D.moving.variation.label
    let d := operationBound D.s P.card
    let b := gaugeBound D.s P.card
    ∃ (U : Data D.s) (N : Numerators D.s), Presents D a U ∧ Numerator P U N ∧ BoundedBy N d ∧
      (∃ σ, IndependentAt P U σ) ∧ ∀ σ, IndependentAt P U σ →
        ((∃ W, Presents D a W ∧ Defined P W) ↔ PolyTest P a N (mapPol σ ∘ N) b) ∧
        ((∃ W, Presents D a W ∧ ArithmeticBounded P W) ↔ AtNodes a U (act U σ) b (nodes P d b)) := by
  obtain ⟨U,N,h,he,hd,hc⟩ := exists_comparison_bound D hp
  have hb : BoundedFrame P U := fits_simple hd he
  refine ⟨U,N,h,he,hd,h.1.exists_independent,fun σ hσ => ?_⟩
  have hk := h.exists_iff_model.trans ((arithmetic_iff_one hp h.1 hσ).trans (hc.poly_iff hp he hd σ))
  exact ⟨hk,((h.bounded_iff hp hb).trans hk).trans
    (poly_iff_nodes he (he.acted hp σ) hd (fun j => map_degree σ (hd j)) (nodes_off P _ _) (nodes_card ..))⟩

end FilteredLine
end
end ZilberPink.Fuchsian
