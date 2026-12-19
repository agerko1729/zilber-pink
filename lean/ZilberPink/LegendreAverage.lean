import ZilberPink.LegendreRadical

/-!
# Positivity of real parts under interval integration
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

theorem integral_re_pos {f : ℝ → ℂ} (hf : Continuous f) (hp : ∀ t, 0 < (f t).re) :
    0 < (∫ t in (0:ℝ)..Real.pi/2, f t).re := by
  have h : (∫ t in (0:ℝ)..Real.pi/2, (f t).re) = (∫ t in (0:ℝ)..Real.pi/2, f t).re :=
    Complex.reCLM.intervalIntegral_comp_comm (hf.intervalIntegrable _ _)
  rw [← h]
  have h₀ : 0 < Real.pi/2 := half_pos Real.pi_pos
  exact intervalIntegral.integral_pos h₀ (Complex.continuous_re.comp hf).continuousOn
    (fun t _ => (hp t).le) ⟨0,⟨le_rfl,h₀.le⟩,hp 0⟩

theorem K_pos {z : ℂ} (h : z ∈ domain) : 0 < (K z).re :=
  integral_re_pos (continuous_kernel h) (kernel_pos h)

theorem K_ne {z : ℂ} (h : z ∈ domain) : K z ≠ 0 := fun he => (K_pos h).ne' (congrArg Complex.re he)

theorem K_div_pos {z w : ℂ} (h : z ∈ domain) (hp : ∀ t, 0 < (kernel z t / w).re) :
    0 < (K z / w).re := by
  have he := integral_re_pos ((continuous_kernel h).div_const w) hp
  simpa only [intervalIntegral.integral_div,K] using he

theorem re_div_pos_symm {a b : ℂ} (h : 0 < (a/b).re) : 0 < (b/a).re := by
  rw [← inv_div,Complex.inv_re]
  exact div_pos h (Complex.normSq_pos.mpr (fun e => h.ne' (congrArg Complex.re e)))
end
end ZilberPink.Legendre
