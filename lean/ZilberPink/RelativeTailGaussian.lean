import ZilberPink.RelativeTailExponential
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Uniform tails for Gaussian relative laws with bounded mean and variance
-/

namespace ZilberPink.Transport.Law

open Function Set Filter
open scoped Topology
noncomputable section

open MeasureTheory

open ProbabilityTheory

def gaussian (m : ℝ) (v : NNReal) : Law :=
  ⟨gaussianReal m v,inferInstance,(memLp_id_gaussianReal' 2 (by norm_num)).integrable_sq⟩

theorem gaussian_bound {m C : ℝ} {v : NNReal} (hm : |m| ≤ C) (hv : (v:ℝ) ≤ C) :
    Integrable expSum (gaussianReal m v) ∧
      (∫ x, expSum x ∂gaussianReal m v) ≤ 2*Real.exp (15*C/2) := by
  have h (t : ℝ) := integrable_exp_mul_gaussianReal (μ := m) (v := v) t
  have he (t : ℝ) : (∫ x, Real.exp (t*x) ∂gaussianReal m v) = Real.exp (m*t + v*t^2/2) :=
    congrFun mgf_fun_id_gaussianReal t
  refine ⟨(h 3).add (h (-3)),?_⟩
  unfold expSum
  rw [integral_add (h 3) (h (-3)),he,he,two_mul]
  have hl := (abs_le.mp hm).1
  have hu := (abs_le.mp hm).2
  exact add_le_add (Real.exp_le_exp.mpr (by linarith only [hu,hv]))
    (Real.exp_le_exp.mpr (by linarith only [hl,hv]))

variable {I : Type*} {l : Filter I} {A : I → Law} {C : ℝ}

theorem smallTails_of_gaussian (h : ∀ᶠ i in l, ∃ (m : ℝ) (v : NNReal),
    |m| ≤ C ∧ (v:ℝ) ≤ C ∧ (A i).μ = gaussianReal m v) : SmallTails l A := by
  apply smallTails_of_exponential (C := 2*Real.exp (15*C/2))
  filter_upwards [h] with i hi
  obtain ⟨m,v,hm,hv,he⟩ := hi
  rw [he]
  exact gaussian_bound hm hv

end
end ZilberPink.Transport.Law
