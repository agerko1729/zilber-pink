import ZilberPink.ReturnTraceDichotomy
import ZilberPink.ConjugateReturnAlgebraic
import ZilberPink.ArithmeticRetractMoving

/-!
# A necessary and sufficient short trace criterion on the moving Lie system
-/

/-!
## Ordinary return tests for arithmetic moving presentations
-/

namespace ZilberPink.Fuchsian.ConjugateReturn

open Matrix Filter Coordinates FilteredLine AffineLine PathCover Infinitesimal
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {P : Finset ℂ} {r : ℕ} {V : Variation (model P) r} {x : punctured P}
    {S : Set (Path x x)} (hp : ∀ t ∈ P, IsAlgebraic ℚ t) {z : Space P}
    (D : V.MonodromySplit (smooth P) z)

theorem algebraic_of_realization {A : ℂ → Mat r} (C : Realization V A) : AlgebraicMatrices S A := by
  have hm : Matches V S A := ⟨_,C.det (of x.val x.property),fun γ _ => C.returnMatrix_eq_betti γ⟩
  exact hm.algebraic

include hp in
theorem of_conjugate_realizations {A : ℂ → Mat r} (C : Realization V A) (ha : LogarithmicEnds P A)
    (h : ∀ σ, ∃ W : Variation (model P) r, Nonempty (Realization W (conjugate σ A))) :
    ArithmeticConnection V := by
  obtain ⟨y⟩ := (inferInstance : Nonempty (Space P))
  obtain ⟨T,ht,he⟩ := exists_generating_loops P (planePoint y)
  apply (iff_algebraic hp C ha he ht).mpr
  intro σ
  obtain ⟨W,⟨R⟩⟩ := h σ
  exact algebraic_of_realization R

include hp in
theorem moving_iff_algebraic {A : ℂ → Mat D.s} (C : Realization D.moving.variation A)
    (ha : LogarithmicEnds P A) (hs : Generates S) (hf : S.Finite) :
    (∃ U, Presents D D.moving.variation.label U ∧ Defined P U) ↔ ∀ σ, AlgebraicMatrices S (conjugate σ A) :=
  (arithmetic_iff_connection D hp).trans (iff_algebraic hp C ha hs hf)

include hp in
theorem moving_iff_one {A : ℂ → Mat D.s} (C : Realization D.moving.variation A)
    (ha : LogarithmicEnds P A) (hs : Generates S) {σ : ArithmeticAut} (hi : IndependentAt P (data A) σ) :
    (∃ U, Presents D D.moving.variation.label U ∧ Defined P U) ↔ Matches D.moving.variation S (conjugate σ A) :=
  (arithmetic_iff_connection D hp).trans (iff_one hp C ha hs hi)

include hp in
theorem moving_of_original {A : ℂ → Mat r} (C : Realization V A) (ha : LogarithmicEnds P A)
    (hs : Generates S) (hf : S.Finite) (h : ∀ σ, AlgebraicMatrices S (conjugate σ A)) :
    ∃ U, Presents D D.moving.variation.label U ∧ Defined P U :=
  ((iff_algebraic hp C ha hs hf).mpr h).presentation hp D

end
end ZilberPink.Fuchsian.ConjugateReturn

/-! ## The short trace criterion -/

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
