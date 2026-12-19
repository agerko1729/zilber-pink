import ZilberPink.ACVDilation

/-! # Translating the grading by the nilpotent flow -/

namespace ZilberPink.Coordinates.WeightEstimate.Chains

open Matrix NormedSpace HodgeMinors
open scoped Matrix.Norms.Frobenius

variable {r : ℕ} {N : Mat r} (D : Chains N)

theorem phase_comm (z : ℂ) : Commute N (phase N z) := ((Commute.refl N).smul_right z).exp_right

theorem Y_flow (z : ℂ) : (D.Y + (2*z) • N) * phase N z = phase N z * D.Y := by
  let F := fun t : ℂ => exp (t • N) * D.Y * exp (t • (-N))
  have h (t : ℂ) : HasDerivAt F ((2:ℂ) • N) t := by
    have hd := ((hasDerivAt_exp_smul_const N t).mul_const D.Y).fun_mul (hasDerivAt_exp_smul_const' (-N) t)
    have he : exp (t • N) * N * D.Y * exp (t • (-N)) +
        exp (t • N) * D.Y * ((-N) * exp (t • (-N))) = (2:ℂ) • N := calc
      _ = exp (t • N) * (-(D.Y * N - N * D.Y)) * exp (t • (-N)) := by noncomm_ring
      _ = _ := by
        rw [D.Y_comm,neg_smul,neg_neg,mul_smul_comm,smul_mul_assoc]
        have hp : exp (t • N) * exp (t • (-N)) = 1 := by
          simpa only [phase,neg_neg,neg_smul,smul_neg] using phase_neg_mul N (-t)
        rw [((Commute.refl N).smul_right t).exp_right.symm.eq,mul_assoc,hp,mul_one]
    rw [← he]
    exact hd
  have hd (t : ℂ) : HasDerivAt (fun t : ℂ => F t - t • ((2:ℂ) • N)) 0 t := by
    simpa only [one_smul,sub_self,id] using (h t).fun_sub ((hasDerivAt_id t).smul_const ((2:ℂ) • N))
  have ht := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) z 0
  simp only [F,smul_smul,zero_mul,zero_smul,exp_zero,one_mul,mul_one,sub_zero] at ht
  rw [mul_comm z,smul_neg,← neg_smul] at ht
  change phase N z * D.Y * phase N (-z) - (2*z) • N = D.Y at ht
  rw [← sub_eq_iff_eq_add.mp ht,mul_assoc,phase_neg_mul,mul_one]

end ZilberPink.Coordinates.WeightEstimate.Chains
