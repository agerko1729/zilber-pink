import ZilberPink.HodgeResidueData

/-! The logarithm acts on each cyclic component by a scalar plus the nilpotent logarithm. -/

namespace ZilberPink.Coordinates.HodgeMinors.Residue.Data

open Matrix NormedSpace
open scoped Matrix.Norms.Frobenius

variable {d : ℕ} {T : Mat d} (D : Data T)

private theorem exp_scalar (z : ℂ) : exp (z • (1 : Mat d)) = Complex.exp z • (1 : Mat d) := by
  rw [Complex.exp_eq_exp_ℂ,← Algebra.algebraMap_eq_smul_one,← Algebra.algebraMap_eq_smul_one]
  exact (map_exp (algebraMap ℂ (Mat d)) (continuous_algebraMap _ _) z).symm

theorem phase_part_mul (z : ℂ) (i : Fin D.m) :
    phase D.part z * projection D.S i = Complex.exp (z*D.eigen i) • projection D.S i := by
  have he : SemiconjBy (projection D.S i) ((z*D.eigen i) • (1 : Mat d)) (z • D.part) := by
    rw [SemiconjBy,mul_smul_comm,mul_one,smul_mul_assoc,D.part_mul,smul_smul]
  calc
    _ = projection D.S i * exp ((z*D.eigen i) • (1 : Mat d)) := he.exp_right.eq.symm
    _ = _ := by rw [exp_scalar,mul_smul_comm,mul_one]

theorem phase_part (z : ℂ) :
    phase D.part z = ∑ i : Fin D.m, Complex.exp (z*D.eigen i) • projection D.S i := by
  simp only [← D.phase_part_mul,← Finset.mul_sum,sum_projection D.S D.pos,mul_one]

theorem phase_L (z : ℂ) : phase D.L z = phase D.part z * phase D.N (z / D.m) := by
  have hc := (D.commute_part D.commute_S).symm.smul_right (D.m:ℂ)⁻¹
  unfold phase L
  rw [smul_add,Matrix.exp_add_of_commute _ _ ((hc.smul_left z).smul_right z),smul_smul,div_eq_mul_inv]

theorem exp_eigen (i : Fin D.m) : Complex.exp (D.eigen i) = root D.m ^ i.val := by
  rw [eigen,mul_comm,Complex.exp_nat_mul]
  rfl

theorem exp_L : exp D.L = T := by
  have h : phase D.part 1 = D.S := by
    rw [D.phase_part]
    simp only [one_mul,D.exp_eigen,← mul_projection D.pos D.S_pow,← Finset.mul_sum,
      sum_projection D.S D.pos,mul_one]
  rw [show exp D.L = phase D.L 1 by simp [phase],D.phase_L,h,S,one_div,mul_assoc,
    phase_neg_mul,mul_one]

theorem phase_power (z : ℂ) :
    phase D.L ((D.m:ℂ)*z) = D.P (Complex.exp (turn*z)) * phase D.N z := by
  rw [D.phase_L,mul_div_cancel_left₀ _ D.m_ne,D.phase_part,P]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Complex.exp_nat_mul,show ↑D.m*z*D.eigen i = (i.val:ℂ)*(turn*z) by
    unfold eigen
    field_simp [D.m_ne]]

theorem P_det {t : ℂ} (ht : t ≠ 0) : (D.P t).det ≠ 0 := by
  have he := congrArg Matrix.det (D.phase_power (logCoord t))
  have hu : Complex.exp (turn * logCoord t) = t := by
    rw [logCoord,mul_inv_cancel_left₀ turn_ne,Complex.exp_log ht]
  rw [det_mul,hu] at he
  exact left_ne_zero_of_mul (he ▸ phase_det _ _)

end ZilberPink.Coordinates.HodgeMinors.Residue.Data
