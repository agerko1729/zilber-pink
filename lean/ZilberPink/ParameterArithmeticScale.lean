import ZilberPink.ParameterPair
import ZilberPink.ParameterRadius

/-!
# The marked parameter configuration from individual height bounds
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover Cut
namespace Equation

def parameterHeight (d h : ℕ) := (max h (pairCost d h):ℕ) * Real.log 2

variable {d h : ℕ} {P : Finset ℂ} {w : punctured P}

theorem marked_parameter (hn : P.Nonempty) (hs : ∀ z ∈ insert w.val P, Clearing d h z) :
    PuncturedLine (puncturedCover P w) P (PathCover.point w) (parameterHeight d h) := by
  have hl := Real.log_pos (by norm_num : (1:ℝ)<2)
  have ht : 0 ≤ parameterHeight d h := by unfold parameterHeight; positivity
  have he : Real.exp (parameterHeight d h) = (2:ℝ)^(max h (pairCost d h)) := by
    rw [parameterHeight,Real.exp_nat_mul,Real.exp_log (by norm_num)]
  refine punctured_line P w hn ht ?_ ?_
  · rw [he]
    exact fun z hz => (hs z hz).size.trans (pow_le_pow_right₀ (by norm_num) (le_max_left _ _))
  rw [Real.exp_neg,he]
  intro z hz u hu hne
  refine le_trans ?_ ((hs z hz).gap (hs u hu) hne)
  rw [inv_pow]
  gcongr
  · norm_num
  exact le_max_right _ _

end Equation

end
end ZilberPink.Energy.Characters
