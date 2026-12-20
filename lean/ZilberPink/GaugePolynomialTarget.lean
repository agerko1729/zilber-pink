import ZilberPink.GaugePolynomialCriterion
import ZilberPink.GaugePolynomialModel

/-!
# A bounded change of frame reaches an arithmetic model whenever one exists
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

/-- The presentation and degree bound are chosen before testing for descent.
Only the target data have to be algebraic. The two inverse gauges can have complex coefficients. -/
theorem arithmetic_iff_bounded_gauge (hp : ∀ t ∈ P, IsAlgebraic ℚ t) :
    let a := D.moving.variation.label
    let b := gaugeBound D.s P.card
    ∃ U, Presents D a U ∧ BoundedFrame P U ∧
      ((∃ W, Presents D a W ∧ Defined P W) ↔
        ∃ W, Presents D a W ∧ ArithmeticBounded P W ∧ PolynomialIso P a U W b) := by
  obtain ⟨U,N,h,he,hd,hc⟩ := exists_comparison_bound D hp
  have hb : BoundedFrame P U := fits_simple hd he
  refine ⟨U,h,hb,?_,?_⟩
  · intro k
    obtain ⟨W,ht,hi⟩ := polynomial_descent hp hb hc (h.exists_iff_model.mp k)
    exact ⟨W,h.change hi.iso (ht.defined hp).regular,ht,hi⟩
  rintro ⟨W,k,ht,_⟩
  exact ⟨W,k,ArithmeticFits.defined ht hp⟩

end FilteredLine
end
end ZilberPink.Fuchsian
