import ZilberPink.BraidTwistTrace
import ZilberPink.BraidTwistArithmetic
import ZilberPink.CharacterSlideTest

/-! An arithmetic Legendre pullback with infinitely many ordinary characters under powers of a single pure slide. -/

namespace ZilberPink.BraidTwist

open Set Function Matrix Coordinates Module
noncomputable section

open AffineLine PathCover Energy.Characters Legendre Filter unitInterval
open scoped Topology

open Fuchsian PlaneVariation LogDegree ScottMotion CharacterSlide Infinitesimal.Equations.Filtered

theorem not_cyclic (x : Surface) : ¬ Cyclic system x := by
  intro hx
  exact infinite_traces (cyclic_at system hx base changePlane isSlide twist_fixes (small * reflected))

theorem infinite_orbit (x : Surface) : (orbit system x).Infinite :=
  fun hf => not_cyclic x ((finite_iff_cyclic system x).mp hf)

variable {A : ℂ → Mat 2} {d : Fin 2 → ℤ} (C : Realization system A) (hn : NormalSplit sites A d) (x : Surface)

theorem comparison : Matches C hn x :=
  (arithmetic_iff_matches C hn sites_algebraic x).mp arithmetic

theorem characters_countably_infinite :
    (AdjointMotion.characters C hn x).Countable ∧ (AdjointMotion.characters C hn x).Infinite := by
  have hc := (countable_iff_matches C hn x).mpr (comparison C hn x)
  refine ⟨(AdjointMotion.countable_characters_iff C hn x).mpr ((countableTraces_iff_one C hn).mp hc),?_⟩
  rw [characters_eq C hn hc]
  exact infinite_orbit x

theorem exceptional_tuple {n : ℕ} (u : Vec n) (hi : Injective u) (he : Finset.univ.image u = sites) :
    u ∈ Exceptional.lowTuples n n :=
  by_contra fun h => not_cyclic base (cyclic_off_low system hi he h base)

/-- Arithmeticity and simultaneous ordinary comparison hold even though the
geometric orbit over the full configuration space is infinite. -/
theorem counterexample : ArithmeticConnection system ∧ OmitsDisks system base ∧
    (allCharacters system base).Countable ∧ (allCharacters system base).Infinite ∧ ¬ Cyclic system base := by
  let M := chosenModel system
  have ha := comparison M.realization M.normalized base
  obtain ⟨hc,hi⟩ := characters_countably_infinite M.realization M.normalized base
  exact ⟨arithmetic,(omitsDisks_iff_matches _ _ _).mpr ha,hc,hi,not_cyclic _⟩

end
end ZilberPink.BraidTwist
