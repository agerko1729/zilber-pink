import ZilberPink.ACHWeight

/-! # Powers of the normalized scalar hyperplane tests -/

namespace ZilberPink.Coordinates.HodgeMinors

open Matrix Plucker Filter PuncturedLine WeightedDisk
open scoped Topology Matrix.Norms.Elementwise

variable {r k : ℕ} {w p : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {H U : ℂ → Mat r} {x : ℂ} {e : Rows r k}

theorem HasBranch.test_pow (h : HasBranch w a Q H U x) (he : Select a p e)
    (s l : Rows r k) (b : ℂ) (m : ℕ) : Test (fun t => HodgeMinors.test w a Q H U e s l b t ^ m) x := by
  obtain ⟨g,D,hg,hd,hp,hm,hv⟩ := h.weights he
  have hf : AnalyticAt ℂ (fun t => g t s - b * g t l) x :=
    (analyticAt_pi_iff.mp hg s).sub (analyticAt_const.fun_mul (analyticAt_pi_iff.mp hg l))
  have hd' : ∀ᶠ t in 𝓝 x, 0 < D t := hd.eventually (lt_mem_nhds hp)
  refine Test.of_weight (hf.pow m) (hd.pow m) (pow_pos hp _) ?_ ?_
  · filter_upwards [hd',hm] with t ht hh
    exact pow_le_pow_left₀ ht.le hh m
  filter_upwards [hv] with t ht
  obtain ⟨c,hc,hg,hD⟩ := ht
  change HodgeMinors.test w a Q H U e s l b t ^ m = ‖(g t s - b * g t l)^m‖^2 / D t^m
  rw [norm_pow,← pow_mul,mul_comm m 2,pow_mul,← div_pow]
  apply congrArg (fun c : ℝ => c^m)
  unfold HodgeMinors.test
  rw [hg,hD]
  simp only [Pi.smul_apply,smul_eq_mul]
  rw [mul_left_comm b,← mul_sub,norm_mul,mul_pow,mul_div_mul_left _ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hc))]

end ZilberPink.Coordinates.HodgeMinors
