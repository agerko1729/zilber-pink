import ZilberPink.StripOperatorProbe
import ZilberPink.StripOperatorTranslate
import ZilberPink.StripOperatorGrowth

/-!
# The two operator estimates along a translated nilpotent ray
-/

namespace ZilberPink.Coordinates.JointCusp.StripOperator

open Function Set Filter
open scoped Topology
noncomputable section

open Matrix StepFrame RayDegree WeightEstimate
open scoped Matrix.Norms.Elementwise
variable {k d r : ℕ}

variable {w j : ℤ} {a : Fin r → ℤ} {N : Fin k → Mat r} {z : Vec k} {m : Fin k → ℕ}
    {D : Chains (generator N (index m))} {L : Mat r} (S : WeilBand.Ray D w a L)

theorem ray_bound (q : Bool) (v : Vec r) (h : if q then v ∈ D.level j else j = 0) :
    Growth (fun n => (test w a q (S.B n) N (z + vertical n • index m)).mulVec v) j := by
  cases q
  · change j = 0 at h
    subst j
    apply growth_of_limit
    simp only [neg_zero,zpow_zero,one_smul,test_grade]
    have he (n : ℕ) : generator N (z + vertical n • index m) =
        vertical n • generator N (index m) + generator N z := by
      simp only [generator,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_smul,Finset.sum_add_distrib,
        Finset.smul_sum,smul_smul,add_comm]
    obtain ⟨x,hx⟩ := S.grading
    have hf : Continuous (fun B : Mat r => (B - generator N z).mulVec v) := by fun_prop
    refine ⟨_,((hf.tendsto x).comp hx).congr' (Eventually.of_forall fun n => ?_)⟩
    simp only [Function.comp_apply,he,sub_add_eq_sub_sub]
  simp only [test_weil]
  exact growth_of_limit (S.scaled j v h)
end
end ZilberPink.Coordinates.JointCusp.StripOperator
