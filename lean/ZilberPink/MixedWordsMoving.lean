import ZilberPink.MixedWordsDyadic
import ZilberPink.FrickeCartanTests

/-!
# Applying the two commutator tests to the moving representatives
-/

namespace ZilberPink.Fuchsian.ThreePointMovingTest

open Set Coordinates AffineLine Trace Arithmetic MixedWords ConjugateReturn
open scoped Matrix.Norms.Frobenius
noncomputable section

local notation "P" => Fricke.points
variable {r : ℕ} {x : Space P} {W : Variation (model P) r}
  (h : ThreePointMovingTest x W) (hx : IsAlgebraic ℚ (planePoint x).val)
  (L : Generators (planePoint x)) (hr : r = 6)

include h hx hr in
theorem ordinary_iff {A : ℂ → Mat r} (C : Realization W A) (ha : LogarithmicEnds P A) :
    ArithmeticConnection W ↔ ∀ σ, Known (conjugateRep (planePoint x) C σ algebraic_zero_one ha) L.word := by
  obtain ⟨s,V,D,he,he'⟩ := h.2.2.2.2
  cases he
  have := eq_of_heq he'
  subst W
  exact (ArithmeticConnection.iff_moving D algebraic_zero_one).symm.trans (arithmetic_iff D L C ha hx hr)

include h hr in
theorem dyadic_iff :
    (traceOrbit (galoisAction algebraic_zero_one hx) (matrixTrace (W.dyadicPi x))).Finite ↔
    (range (substituted hx W L.betti)).Finite ∧ (range (substituted hx W (L.betti*L.betti))).Finite := by
  obtain ⟨s,V,D,he,he'⟩ := h.2.2.2.2
  cases he
  have := eq_of_heq he'
  subst W
  exact (hasAdjoint_iff algebraic_zero_one hx D).symm.trans (adjoint_iff hx D L hr)

end
end ZilberPink.Fuchsian.ThreePointMovingTest
