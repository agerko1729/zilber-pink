import ZilberPink.EulerPairs
import ZilberPink.LegendrePair
import ZilberPink.TransvectionDilation

/-!
# Logarithmic Lie presentations of the shifted and dilated pairs
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates UpperCharts

open AffineLine Fuchsian

theorem first_ends : first.LinearEnds 0 1 :=
  ⟨zero_ne_one,fun x => by simp [first,shifted,linearCoord]⟩

theorem second_ends : second.LinearEnds 1 2 :=
  ⟨by norm_num,fun x => by norm_num [second,shifted,linearCoord]⟩

def pairMoving {z : Space triple} (D : pair.MonodromySplit (smooth triple) z) :
    Realization D.moving.variation (movingSystem D.E 0 1 1 2) :=
  Parameter.movingRealization first_ends second_ends first_loop second_loop D

theorem pairMoving_arithmetic {z : Space triple} (D : pair.MonodromySplit (smooth triple) z) :
    LogarithmicEnds triple (movingSystem D.E 0 1 1 2) ∧ Equivariant triple (movingSystem D.E 0 1 1 2) ∧
      EquivariantBracket ((pairMoving D).bracket (D.E.br ℂ)) := by
  apply Parameter.movingRealization_arithmetic first_ends second_ends first_loop second_loop D
    isAlgebraic_zero isAlgebraic_one isAlgebraic_one
  rw [← one_add_one_eq_two]
  exact isAlgebraic_one.add isAlgebraic_one

namespace Dilation

variable {c : ℂ} (h : c ≠ 0) (hp : c ≠ 1) (hm : c ≠ -1)

theorem left_ends (c : ℂ) : (left c).LinearEnds 0 1 :=
  ⟨zero_ne_one,fun x => by simp [left_f,linearCoord]⟩

theorem right_ends : (right h).LinearEnds (lower c) (upper c) := by
  have hz : upper c - lower c = c⁻¹ := by
    unfold upper lower
    ring
  refine ⟨(sub_ne_zero.mp (hz.symm ▸ inv_ne_zero h)).symm,fun x => ?_⟩
  rw [linearCoord,hz,div_inv_eq_mul]
  unfold right lower
  dsimp only
  field_simp
  ring

variable {z : Space (poles c)} (D : (system h).MonodromySplit (smooth (poles c)) z)

def movingRealization :
    Realization D.moving.variation (movingSystem D.E 0 1 (lower c) (upper c)) :=
  Parameter.movingRealization (left_ends c) (right_ends h)
    (independent_loops h hp hm z).1 (independent_loops h hp hm z).2 D

theorem movingRealization_arithmetic (hc : IsAlgebraic ℚ c) :
    LogarithmicEnds (poles c) (movingSystem D.E 0 1 (lower c) (upper c)) ∧
      Equivariant (poles c) (movingSystem D.E 0 1 (lower c) (upper c)) ∧
      EquivariantBracket ((movingRealization h hp hm D).bracket (D.E.br ℂ)) := by
  have h₂ : IsAlgebraic ℚ (1/2 : ℂ) := by
    rw [one_div,← one_add_one_eq_two]
    exact (isAlgebraic_one.add isAlgebraic_one).inv
  have he : IsAlgebraic ℚ ((1/2 : ℂ)/c) := by
    rw [div_eq_mul_inv]
    exact h₂.mul hc.inv
  exact Parameter.movingRealization_arithmetic (left_ends c) (right_ends h)
    (independent_loops h hp hm z).1 (independent_loops h hp hm z).2 D
    isAlgebraic_zero isAlgebraic_one (h₂.sub he) (h₂.add he)

end Dilation
end
end ZilberPink.Legendre
