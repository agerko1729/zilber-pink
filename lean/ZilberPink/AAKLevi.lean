import ZilberPink.AAKSupport

/-!
# A maximum principle for simultaneous differential estimates

The sum of absolute values yields a square-root bound for the
differential of each test. The size of the auxiliary barrier
and the strength of the exponential damping play no role.
-/

namespace ZilberPink.Sampling

open Filter Coordinates
open scoped Topology

variable {d n k : ℕ} {F : Vec d → Vec n} {q : Fin k → Vec d → ℂ}
    {b : Vec d → ℂ} {ε δ : ℝ}

theorem differential_le_of_max (hF : AnalyticAt ℂ F 0) (hq : ∀ i, AnalyticAt ℂ (q i) 0)
    (hb : AnalyticAt ℂ b 0) (h₀ : b 0 ≠ 0) (he : 0 < ε) (hd : 0 < δ)
    (h : IsLocalMax (fun t => ‖b t‖ * Real.exp (-δ * (sqLength (F t) - ε * ∑ i, ‖q i t‖))) 0)
    (v : Vec d) (i : Fin k) :
    ‖fderiv ℂ (q i) 0 v‖^2 ≤ 4 * ‖q i 0‖ * (sqLength (fderiv ℂ F 0 v) / ε) := by
  choose s hs hs₀ hle hdiff using fun j => exists_square_support (hq j) v (sqLength (fderiv ℂ F 0 v) / ε)
  let A := fun t j => s j t
  have ha : AnalyticAt ℂ A 0 := analyticAt_pi_iff.mpr hs
  let φ := fun t => ((-δ⁻¹ : ℝ) : ℂ) * Complex.log (b t / b 0)
  have hlog : AnalyticAt ℂ (fun t => Complex.log (b t / b 0)) 0 :=
    (hb.div analyticAt_const h₀).clog (by simp [h₀])
  have hφ : AnalyticAt ℂ φ 0 := analyticAt_const.fun_mul hlog
  let H := fun t => sqLength (F t) - ε * ∑ j, ‖q j t‖
  have hr (t) (ht : b t ≠ 0) :
      δ * (H t + (φ t).re) = Real.log ‖b 0‖ - Real.log (‖b t‖ * Real.exp (-δ * H t)) := by
    have hn := norm_ne_zero_iff.mpr ht
    simp only [φ,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
      Complex.log_re,norm_div,Real.log_div hn (norm_ne_zero_iff.mpr h₀),
      Real.log_mul hn (Real.exp_ne_zero _),Real.log_exp]
    field_simp
    ring
  have hstart : sqLength (A 0) = ∑ j, ‖q j 0‖ := by simp only [sqLength,A,← Complex.sq_norm,hs₀]
  have hm : IsLocalMin (fun t => sqLength (F t) - ε * sqLength (A t) + (φ t).re) 0 := by
    filter_upwards [h,hb.continuousAt.eventually_ne h₀,eventually_all.mpr hle] with t ht hn hq
    have hh : H 0 + (φ 0).re ≤ H t + (φ t).re := by
      apply le_of_mul_le_mul_left _ hd
      rw [hr _ h₀,hr _ hn]
      exact sub_le_sub_left (Real.log_le_log (mul_pos (norm_pos_iff.mpr hn) (Real.exp_pos _)) ht) _
    have hq' : sqLength (A t) ≤ ∑ j, ‖q j t‖ := by
      simp only [sqLength,A,← Complex.sq_norm]
      exact Finset.sum_le_sum fun j _ => hq j
    rw [hstart]
    exact hh.trans (add_le_add_left (sub_le_sub_left (mul_le_mul_of_nonneg_left hq' he.le) _) _)
  have hl := leviMinimum_le hF ha hφ hm v
  apply hdiff i
  apply (le_div_iff₀ he).mpr
  rw [mul_comm]
  apply le_trans _ hl
  apply mul_le_mul_of_nonneg_left _ he.le
  have hi := DFunLike.congr_fun (fderiv_apply ha.differentiableAt i) v
  change fderiv ℂ (s i) 0 v = fderiv ℂ A 0 v i at hi
  rw [hi,Complex.sq_norm]
  exact Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (fderiv ℂ A 0 v j)) (Finset.mem_univ i)

end ZilberPink.Sampling
