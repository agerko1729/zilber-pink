import ZilberPink.ModularDescentElliptic
import ZilberPink.ModularDescentTate
import ZilberPink.TransvectionIrreducible

/-!
# Arithmetic filtered connections in rank two and positive period
-/

namespace ZilberPink.Fuchsian

open Coordinates AffineLine Legendre.ModularDescent FilteredLine
noncomputable section

variable {P : Finset ℂ} {V : Variation (model P) 2} (hp : ∀ t ∈ P, IsAlgebraic ℚ t)
    (hn : 0 < V.data.p (whole (Space P)))

include hp hn in
theorem arithmetic_rank_two_positive : ArithmeticConnection V := by
  obtain ⟨n,h⟩ := V.elliptic_shift hn
  exact arithmetic_of_same hp (arithmetic_elliptic hp h (hn.trans_le (V.period_le_shift n _))) rfl

include hp hn in
theorem filtered_rank_two_positive :
    ∃ (B : ℂ → Mat 2) (E : Realization V B), ArithmeticRegular P B ∧ LogarithmicEnds P B ∧
      (∀ z p, E.filtration z p = step V.label 1 p) := by
  obtain ⟨z⟩ := (inferInstance : Nonempty (Space P))
  exact (arithmetic_rank_two_positive hp hn).filtered hp
    (HiggsGerm.endVanishing_of_irreducible (V.irreducible_two_of_period (smooth P) z hn))

include hp hn in
theorem moving_rank_two_positive {z : Space P} (D : V.MonodromySplit (smooth P) z) :
    ∃ T, Presents D D.moving.variation.label T ∧ Defined P T :=
  (arithmetic_rank_two_positive hp hn).presentation hp D

end
end ZilberPink.Fuchsian
