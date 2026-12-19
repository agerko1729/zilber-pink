import ZilberPink.LegendreDelta

/-!
# The discriminant as a holomorphic unit times the square of the nome
-/

namespace ZilberPink.Legendre.Delta

open Complex
noncomputable section

def nome (z : ℂ) : ℂ := Complex.exp (Real.pi * Complex.I * z)

def unit (q : ℂ) : ℂ := (∏' n : ℕ, (1 - q^(n+1))) ^ 24

theorem analytic_nome (z : ℂ) : AnalyticAt ℂ nome z := by
  unfold nome
  fun_prop

theorem nome_ne (z : ℂ) : nome z ≠ 0 := exp_ne_zero _

theorem nome_add_one (z : ℂ) : nome (z+1) = -nome z := by
  simp [nome,mul_add,exp_add]

theorem nome_sub_one (z : ℂ) : nome (z-1) = -nome z := by
  rw [← neg_neg (nome (z-1)),← nome_add_one,sub_add_cancel]

theorem nome_double (z : ℂ) : nome (2*z) = nome z^2 := by
  rw [two_mul,nome,mul_add,exp_add,pow_two]
  rfl

theorem nome_half (z : ℂ) : nome (z/2)^2 = nome z := by
  rw [← nome_double,show 2*(z/2) = z by ring]

theorem norm_nome_lt_one {z : ℂ} (hz : 0 < z.im) : ‖nome z‖ < 1 := by
  rw [nome,Complex.norm_exp,Real.exp_lt_one_iff]
  simpa [mul_re,mul_im] using mul_pos Real.pi_pos hz

theorem analytic_unit {q : ℂ} (hq : ‖q‖ < 1) : AnalyticAt ℂ unit q :=
  (ModularForm.differentiableOn_tprod_one_sub_pow.analyticAt
    (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hq))).pow _

@[simp] theorem unit_zero : unit 0 = 1 := by simp [unit]

variable {z : ℂ}

theorem disc_eq (hz : 0 < z.im) : disc z = nome z ^ 2 * unit (nome z ^ 2) := by
  have he : Function.Periodic.qParam 1 z = nome z^2 := by
    rw [← nome_double]
    simp only [Function.Periodic.qParam,ofReal_one,div_one,nome]
    congr 1
    ring
  have hu := ModularForm.discriminant_eq_q_prod (⟨z,hz⟩ : UpperHalfPlane)
  change disc z = Function.Periodic.qParam 1 z * ∏' n : ℕ, (1 - Function.Periodic.qParam 1 z ^ (n+1)) ^ 24 at hu
  rw [he] at hu
  rw [hu,unit,(ModularForm.multipliable_one_sub_pow (q := nome z^2)
    (by rw [← nome_double]; exact norm_nome_lt_one (double_pos hz))).tprod_pow]

theorem h_eq (hz : 0 < z.im) : h z = 4096 * nome z^2 * unit (nome z^4) / unit (nome z^2) := by
  rw [h,disc_eq (double_pos hz),disc_eq hz,nome_double,show (nome z ^ 2)^2 = nome z ^ 4 by ring]
  field_simp [nome_ne z]

theorem g_eq (hz : 0 < z.im) : g z = unit (nome z) / (nome z * unit (nome z^2)) := by
  rw [g,disc_eq (half_pos hz),disc_eq hz,nome_half]
  field_simp [nome_ne z]

end
end ZilberPink.Legendre.Delta
