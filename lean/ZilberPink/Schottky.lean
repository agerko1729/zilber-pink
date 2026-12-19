import ZilberPink.SchottkyGrowth
import ZilberPink.SchottkyOmit

/-!
# An infinitesimal Schottky estimate

The constant is absolute. Only the two omitted values,
holomorphy on the open disk and the value at its center
enter the estimate.
-/

namespace ZilberPink.Schottky

open Metric Filter
open scoped Topology

private theorem norm_sinh_le (z : ℂ) : ‖Complex.sinh z‖ ≤ 1 + ‖Complex.cosh z‖ := by
  have h := norm_sub_le (Complex.cosh z ^ 2) (1:ℂ)
  rw [← Complex.sinh_sq,norm_pow,norm_pow,norm_one] at h
  nlinarith [norm_nonneg (Complex.cosh z)]

private theorem norm_turn_sinh (u v : ℂ) (h : turn * Complex.cosh u = Complex.log v) :
    ‖turn * Complex.sinh u‖ ≤ 12 * (1 + |Real.log ‖v‖|) := by
  have he := Complex.norm_le_abs_re_add_abs_im (Complex.log v)
  rw [Complex.log_re,Complex.log_im] at he
  calc
    _ ≤ ‖turn‖ * (1 + ‖Complex.cosh u‖) := by rw [norm_mul]; gcongr; exact norm_sinh_le u
    _ = 2 * Real.pi + ‖Complex.log v‖ := by rw [mul_add,mul_one,← norm_mul,h,norm_turn]
    _ ≤ _ := by linarith [Complex.abs_arg_le_pi v,Real.pi_lt_four,abs_nonneg (Real.log ‖v‖)]

theorem norm_deriv_le {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (h₀ : ∀ z ∈ ball (0:ℂ) 1, f z ≠ 0) (h₁ : ∀ z ∈ ball (0:ℂ) 1, f z ≠ 1) :
    ‖deriv f 0‖ ≤ 16000 * ‖f 0‖ * (1 + |Real.log ‖f 0‖|) := by
  obtain ⟨g,hg,hz,he⟩ := exists_lift hf h₀ h₁
  have ho (u : ℂ) : ∃ b : ℂ, ‖u-b‖ ≤ 10 ∧ ∀ z ∈ ball (0:ℂ) 1, g z ≠ b := by
    obtain ⟨b,k,hb,hk⟩ := exists_nearby_integer_cosh u
    refine ⟨b,hb,fun z hzc hh => h₁ z hzc ?_⟩
    rw [← he z hzc,hh,hk,exp_turn_mul]
  have hsmall : ‖deriv g 0‖ ≤ 1300 := by
    exact (deriv_of_omitted hg (by norm_num) ho).trans (by norm_num)
  have hmem : ball (0:ℂ) 1 ∈ 𝓝 0 := ball_mem_nhds _ zero_lt_one
  have hh : f =ᶠ[𝓝 0] fun z => Complex.exp (turn * Complex.cosh (g z)) :=
    Filter.Eventually.mono hmem fun z ht => (he z ht).symm
  have ha := (hg.differentiableAt hmem).hasDerivAt
  have hd := ((ha.ccosh.const_mul turn).cexp.congr_of_eventuallyEq hh).deriv
  have hu : deriv f 0 = f 0 * (turn * Complex.sinh (g 0)) * deriv g 0 := by
    rw [hd,he 0 (mem_ball_self zero_lt_one)]
    ring
  calc
    _ = ‖f 0‖ * ‖turn * Complex.sinh (g 0)‖ * ‖deriv g 0‖ := by rw [hu,norm_mul,norm_mul]
    _ ≤ ‖f 0‖ * (12 * (1 + |Real.log ‖f 0‖|)) * 1300 := by
      gcongr
      exact norm_turn_sinh _ _ hz
    _ = 15600 * ‖f 0‖ * (1 + |Real.log ‖f 0‖|) := by ring
    _ ≤ _ := by gcongr; norm_num

end ZilberPink.Schottky
