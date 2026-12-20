import ZilberPink.FlagDegreeGrowth
import ZilberPink.HodgeResidueExponential

/-!
# A fixed growth order for the normalized logarithmic phase

The semisimple factor has bounded modulus. The nilpotent
factor is polynomial in a logarithm.
-/

namespace ZilberPink.Coordinates.FlagDegree

open Matrix Filter HodgeMinors HodgeMinors.Residue
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {r : ℕ} {T : Mat r} (D : HodgeMinors.Residue.Data T)

private theorem exponential_le (i : Fin D.m) {t : ℂ} (hn : t ≠ 0) (ht : ‖t‖ ≤ 1) :
    ‖Complex.exp (logCoord t * D.eigen i)‖ ≤ 1 := by
  have he : logCoord t * D.eigen i = Complex.log t * ((i.val:ℝ) / D.m : ℝ) := by
    unfold logCoord HodgeMinors.Residue.Data.eigen
    push_cast
    field_simp [turn_ne,D.m_ne]
  rw [Complex.norm_exp,Real.exp_le_one_iff,he,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero,Complex.log_re]
  exact mul_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (norm_pos_iff.mpr hn).le ht) (by positivity)

theorem phase_part_bound : Mild (fun t => phase D.part (logCoord t)) 0 := by
  let C := ∑ i : Fin D.m, ‖projection D.S i‖
  refine ⟨C,Finset.sum_nonneg fun _ _ => norm_nonneg _,?_⟩
  filter_upwards [eventually_disk] with t ht i j
  rw [pow_zero,one_mul]
  rw [D.phase_part,Matrix.sum_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => ?_)
  rw [Matrix.smul_apply,smul_eq_mul,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (exponential_le D u ht.1 ht.2.le)).trans
    ((norm_le_pi_norm (projection D.S u i) j).trans (norm_le_pi_norm (projection D.S u) i))

theorem phase_nil_bound : Mild (fun t => phase D.N (logCoord t / D.m)) 1 := by
  obtain ⟨C,n,h⟩ := (LogPolynomial.Frame.exp_nilpotent D.nilp).polynomial_bound
  let L := fun t => (D.m:ℂ)⁻¹ * logCoord t
  have hL : LogPolynomial.Growth (𝓝[≠] (0:ℂ)) id L :=
    (logCoord_growth (l := 𝓝[≠] (0:ℂ)) (t := id) nhdsWithin_le_nhds self_mem_nhdsWithin).scale (inv_ne_zero D.m_ne)
  refine ⟨C,Nat.cast_nonneg _,?_⟩
  filter_upwards [hL.large.eventually (eventually_ge_atTop 1),
    (hL.small n).eventually (Metric.ball_mem_nhds _ zero_lt_one)] with t ht hn i j
  have hu : ‖t‖ * ‖L t‖^n ≤ 1 := by
    simpa only [id_eq,norm_mul,norm_pow] using (mem_ball_zero_iff.mp hn).le
  rw [pow_one,div_eq_inv_mul]
  calc
    _ ≤ ‖t‖ * ((C:ℝ) * ‖L t‖^n) :=
      mul_le_mul_of_nonneg_left (h.self_of_nhds (L t) ht i j) (norm_nonneg _)
    _ ≤ C := by rw [mul_left_comm]; exact mul_le_of_le_one_right (Nat.cast_nonneg _) hu

theorem phase_bound : Mild (fun t => phase D.L (logCoord t)) 1 := by
  simp_rw [D.phase_L]
  exact (phase_part_bound D).mul (phase_nil_bound D)

end
end ZilberPink.Coordinates.FlagDegree
