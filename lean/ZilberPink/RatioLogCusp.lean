import ZilberPink.RatioLogRate
import ZilberPink.RatioLogRadical

/-!
# Separation of the logarithm of a positive algebraic number from cusp exponents
-/

namespace ZilberPink.RatioLog

open Filter Set CauchyJet
open scoped Topology
noncomputable section

def turn : ℂ := 2*(Real.pi:ℂ)*Complex.I

theorem turn_norm : 1 ≤ ‖turn‖ := by
  rw [turn,norm_mul,norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_of_nonneg Real.pi_pos.le]
  norm_num
  linarith [Real.two_le_pi]

theorem turn_ne : turn ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le turn_norm)

theorem turn_approximant (d e a n m : ℕ) (h : 0 < a) :
    turn * approximant d e a n m =
      ((Real.pi*d*Real.sqrt n - Real.pi*((e:ℝ)*Real.sqrt m/a) : ℝ) : ℂ) := by
  unfold turn approximant radical
  push_cast
  field_simp [h.ne']
  ring_nf
  rw [Complex.I_sq]
  ring

theorem separation_approximant (d e : ℕ) {U : ℝ} (hU : 0 < U) (hne : U ≠ 1) (halg : IsAlgebraic ℚ (U:ℂ)) :
    ∀ᶠ n : ℕ in atTop, ∀ m ≤ n, ∀ a : ℕ, 0 < a → a ≤ n+1 →
      1 ≤ rate n * |Real.pi*d*Real.sqrt n - (Real.log U + Real.pi*((e:ℝ)*Real.sqrt m/a))| := by
  let γ := (Real.log U:ℂ)/turn
  have hγ : turn * γ = (Real.log U:ℂ) := mul_div_cancel₀ _ turn_ne
  have hα : Complex.exp (turn*γ) = (U:ℂ) := by rw [hγ,← Complex.ofReal_exp,Real.exp_log hU]
  have hi : Function.Injective (fun s : ℕ => Complex.exp (turn*γ)^s) := by
    rw [hα]
    intro i j hh
    have he := congrArg (fun x : ℂ => Real.log ‖x‖) hh
    simp only [norm_pow,Complex.norm_real,Real.norm_of_nonneg hU.le,Real.log_pow] at he
    exact Nat.cast_injective (mul_right_cancel₀ (Real.log_ne_zero_of_pos_of_ne_one hU hne) he)
  have hr := separation (w:=turn) Complex.exp_two_pi_mul_I turn_norm (hα.symm ▸ halg) hi 4
  filter_upwards [width_top.eventually hr,eventually_ge_atTop (d+e+2)] with n hn ha' m hm a ha hb
  have h : (d+e+2)*(n+1)^2 ≤ 2^width n := calc
    _ ≤ (n+1)*(n+1)^2 := Nat.mul_le_mul_right _ (by omega)
    _ = (n+1)^3 := by ring
    _ ≤ _ := width_bound n
  let β := approximant d e a n m
  have hl : (rate n)⁻¹ ≤ ‖β-γ‖ := (hn β (bounded_approximant ha hb hm h)).le
  have he : ‖turn*(β-γ)‖ = |Real.pi*d*Real.sqrt n - (Real.log U + Real.pi*((e:ℝ)*Real.sqrt m/a))| := by
    rw [mul_sub,hγ,turn_approximant d e a n m ha,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    congr 1
    ring
  rw [← he,norm_mul]
  calc
    1 = rate n * (rate n)⁻¹ := (mul_inv_cancel₀ (rate_pos n).ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (hl.trans (le_mul_of_one_le_left (norm_nonneg _) turn_norm)) (rate_pos n).le

end
end ZilberPink.RatioLog
