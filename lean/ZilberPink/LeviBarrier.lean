import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import ZilberPink.LeviMinimum

namespace ZilberPink.Coordinates

open Filter
open scoped Topology

/-- A nonvanishing holomorphic factor contributes the real part
of a holomorphic logarithm near the maximum. -/
theorem injective_of_leviMax {d k n : ℕ} {F : Vec d → Vec k} {A : Vec d → Vec n}
    {g : Vec d → ℂ} {ε : ℝ}
    (hF : AnalyticAt ℂ F 0) (hA : AnalyticAt ℂ A 0) (hg : AnalyticAt ℂ g 0)
    (hi : Function.Injective (fderiv ℂ A 0)) (h₀ : g 0 ≠ 0) (he : 0 < ε)
    (h : IsLocalMax (fun t => ‖g t‖ * Real.exp (sqLength (A t) - ε * sqLength (F t))) 0) :
    Function.Injective (fderiv ℂ F 0) := by
  let φ := fun t => ((-ε⁻¹ : ℝ) : ℂ) * Complex.log (g t / g 0)
  have hlog : AnalyticAt ℂ (fun t => Complex.log (g t / g 0)) 0 :=
    (hg.div analyticAt_const h₀).clog (by simp [h₀])
  have hφ : AnalyticAt ℂ φ 0 := analyticAt_const.fun_mul hlog
  let W := fun t => sqLength (A t) - ε * sqLength (F t)
  have hr (t) (ht : g t ≠ 0) :
      ε * (sqLength (F t) - ε⁻¹ * sqLength (A t) + (φ t).re) =
        Real.log ‖g 0‖ - Real.log (‖g t‖ * Real.exp (W t)) := by
    have hn := norm_ne_zero_iff.mpr ht
    simp only [φ, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.log_re, norm_div, Real.log_div hn (norm_ne_zero_iff.mpr h₀),
      Real.log_mul hn (Real.exp_ne_zero _), Real.log_exp, W]
    field_simp
    ring
  apply injective_of_leviMinimum (inv_pos.mpr he) hF hA hφ hi
  filter_upwards [h, hg.continuousAt.eventually_ne h₀] with t ht hn
  apply le_of_mul_le_mul_left _ he
  rw [hr _ h₀, hr _ hn]
  exact sub_le_sub_left (Real.log_le_log (mul_pos (norm_pos_iff.mpr hn) (Real.exp_pos _)) ht) _

end ZilberPink.Coordinates
