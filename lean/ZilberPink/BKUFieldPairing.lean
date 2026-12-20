import ZilberPink.BKUFieldEquation
import ZilberPink.BKUFieldJet

/-!
# Pairing covariant rows with a flat section
-/

namespace ZilberPink.Coordinates.CovariantRow

open Function Set Filter
open scoped Topology
noncomputable section

open Matrix Module
variable {m n r : ℕ}

variable {x : Vec n} {C : Specialization.Chart x m} (E : Equation C r)
    {b u : Vec m → Vec r}

namespace Equation

theorem diff_center (hb : Regular C b) (i : Fin m) :
    E.diff i b 0 = E.frame.act i (b 0) := by
  ext j
  exact congrArg (· + ((E.A 0 i)ᵀ.mulVec (b 0)) j)
    ((hb j).derivation_eq_fderiv C.analytic (speed C i).choose_spec).symm

theorem word_center (hb : Regular C b) (l : List (Fin m)) :
    E.word b l 0 = E.frame.word (b 0) l := by
  induction l with
  | nil => rfl
  | cons i l ih => exact (E.diff_center (E.regular_word hb l) i).trans (congrArg (E.frame.act i) ih)

def pair (b u : Vec m → Vec r) (t : Vec m) := b t ⬝ᵥ u t

theorem analytic_pair (hb : Regular C b) (hu : E.Solution u) : AnalyticAt ℂ (pair b u) 0 :=
  Finset.analyticAt_fun_sum Finset.univ fun j _ =>
    ((hb j).analyticAt C.analytic).fun_mul (analyticAt_pi_iff.mp hu.1 j)

theorem along_pair (hb : Regular C b) (hu : E.Solution u) (i : Fin m) :
    along i (pair b u) =ᶠ[𝓝 0] pair (E.diff i b) u := by
  have ha := eventually_all.mpr fun j => ((hb j).analyticAt C.analytic).eventually_analyticAt
  filter_upwards [ha,hu.1.eventually_analyticAt,hu.2] with t ha hv he
  have hk := analyticAt_pi_iff.mp hv
  unfold pair diff
  rw [add_dotProduct,dotProduct_comm ((E.A t i)ᵀ.mulVec (b t)),Matrix.dotProduct_transpose_mulVec]
  unfold along dotProduct
  rw [fderiv_fun_sum (fun j _ => ((ha j).fun_mul (hk j)).differentiableAt),
    ContinuousLinearMap.sum_apply,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [fderiv_fun_mul (ha j).differentiableAt (hk j).differentiableAt,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,←he i j]
  simp only [smul_eq_mul,along]
  ring

theorem iterate_pair (hb : Regular C b) (hu : E.Solution u) (l : List (Fin m)) :
    iterate (pair b u) l =ᶠ[𝓝 0] pair (E.word b l) u := by
  induction l with
  | nil => exact .rfl
  | cons i l ih => exact (along_congr ih i).trans (E.along_pair (E.regular_word hb l) hu i)

end Equation

end
end ZilberPink.Coordinates.CovariantRow
