import ZilberPink.ReturnTraceDichotomy
import ZilberPink.ConjugateReturnMoving

/-!
# A necessary and sufficient short trace criterion on the moving Lie system
-/

namespace ZilberPink.Fuchsian.ConjugateReturn

open Coordinates FilteredLine AffineLine PathCover Infinitesimal
noncomputable section

variable {P : Finset ℂ} {r : ℕ} {V : Variation (model P) r} {x : punctured P}
    {S : Set (Path x x)} (hp : ∀ t ∈ P, IsAlgebraic ℚ t) {z : Space P}
    (D : V.MonodromySplit (smooth P) z)

include hp in
theorem moving_iff_one_short {A : ℂ → Mat D.s} (C : Realization D.moving.variation A)
    (ha : LogarithmicEnds P A) (hs : Generates S) (hx : IsAlgebraic ℚ x.val)
    {σ : ArithmeticAut} (hi : IndependentAt P (data A) σ) :
    (∃ U, Presents D D.moving.variation.label U ∧ Defined P U) ↔ TraceMatch D.moving.variation S (conjugate σ A) :=
  (arithmetic_iff_connection D hp).trans (iff_one_short hp C ha hs hx hi)

include hp in
theorem moving_iff_nondense_short {A : ℂ → Mat D.s} (C : Realization D.moving.variation A)
    (ha : LogarithmicEnds P A) (hs : Generates S) (hx : IsAlgebraic ℚ x.val) :
    (∃ U, Presents D D.moving.variation.label U ∧ Defined P U) ↔
      ∀ γ ∈ shortLoops S D.s, ¬ Dense (traceValues A γ) :=
  (arithmetic_iff_connection D hp).trans (iff_nondense_short hp C ha hs hx)

include hp in
theorem moving_of_original_short {A : ℂ → Mat r} (C : Realization V A) (ha : LogarithmicEnds P A)
    (hs : Generates S) (hx : IsAlgebraic ℚ x.val) (h : ∀ γ ∈ shortLoops S r, ¬ Dense (traceValues A γ)) :
    ∃ U, Presents D D.moving.variation.label U ∧ Defined P U :=
  ((iff_nondense_short hp C ha hs hx).mpr h).presentation hp D

end
end ZilberPink.Fuchsian.ConjugateReturn
