import ZilberPink.MotionPairs

/-!
# Smooth logarithmic interpolation of scalar data on pairs of punctures
-/

namespace ZilberPink.Energy.Motion

open Function Set Filter
open scoped Topology
noncomputable section

variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] (p : ι ↪ ℂ)

variable (s : Pair ι → ℝ)

def cap := ∑ a, |s a|
def kernel (x : ℂ) := Real.exp (-cap s) + ∑ a, Real.exp (-s a) * factor p a x
def estimate (x : ℂ) := -Real.log (kernel p s x)

omit [Nonempty ι] in
theorem le_cap (a : Pair ι) : |s a| ≤ cap s :=
  Finset.single_le_sum (fun b _ => abs_nonneg (s b)) (Finset.mem_univ a)

theorem factor_nonneg (a : Pair ι) (x : ℂ) : 0 ≤ factor p a x := by
  rw [factor_repr]
  positivity

theorem factor_le_one (a : Pair ι) (x : ℂ) : factor p a x ≤ 1 := by
  by_cases h : x ∈ range p
  · obtain ⟨i,rfl⟩ := h
    have he := weight_mul_sq p i (p i)
    simp only [sq,sub_self,norm_zero,zero_pow two_ne_zero,mul_zero] at he
    simp [factor,← he]
  rw [factor_repr]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_penalty p a h))

theorem le_kernel (x : ℂ) : Real.exp (-cap s) ≤ kernel p s x :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun a _ => mul_nonneg (Real.exp_pos _).le (factor_nonneg p a x))

theorem kernel_pos (x : ℂ) : 0 < kernel p s x := (Real.exp_pos _).trans_le (le_kernel p s x)

theorem smooth_estimate : ContDiff ℝ 1 (estimate p s) := by
  have hk : ContDiff ℝ 1 (kernel p s) :=
    contDiff_const.add (ContDiff.sum fun a _ => contDiff_const.mul (smooth_factor p a))
  exact (hk.log fun x => (kernel_pos p s x).ne').neg

theorem bounded_estimate : ∃ M : ℝ, ∀ x, |estimate p s x| ≤ M := by
  let T := Real.exp (-cap s) + ∑ a, Real.exp (-s a)
  refine ⟨max (Real.log T) (cap s),fun x => abs_le.mpr ⟨?_,?_⟩⟩
  · have ht : kernel p s x ≤ T := add_le_add le_rfl (Finset.sum_le_sum fun a _ =>
      mul_le_of_le_one_right (Real.exp_pos _).le (factor_le_one p a x))
    exact neg_le_neg ((Real.log_le_log (kernel_pos p s x) ht).trans (le_max_left ..))
  have hl := Real.log_le_log (Real.exp_pos _) (le_kernel p s x)
  simp only [Real.log_exp] at hl
  exact (neg_le.mp hl).trans (le_max_right ..)

theorem estimate_bound {x : ℂ} (hx : x ∉ range p) (v : ℂ) (hv : ‖v‖ ≤ 1) :
    |fderiv ℝ (estimate p s) x v| ≤ 6 / radius p x := by
  have hk : Rel x (6 / radius p x) (kernel p s) := by
    refine ((Rel.const (Real.exp_pos _).le).mono (div_nonneg (by norm_num) (radius_pos p hx).le)).add
      (Rel.sum _ fun a _ => ?_)
    simpa only [zero_add] using (Rel.const (Real.exp_pos (-s a)).le).mul (factor_rel p a hx)
  unfold estimate
  rw [(hk.diff.log (kernel_pos p s x).ne').hasFDerivAt.fun_neg.fderiv]
  change |-fderiv ℝ (fun z => Real.log (kernel p s z)) x v| ≤ _
  rw [abs_neg]
  exact hk.log (kernel_pos p s x) v hv

end
end ZilberPink.Energy.Motion
