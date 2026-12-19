import ZilberPink.ACVGrowth

/-!
# Removing the error in the untwisted analytic frame
-/

namespace ZilberPink.Coordinates.WeightEstimate.Chains

open Filter Matrix
open scoped Topology Matrix.Norms.Elementwise

noncomputable section

variable {r : ℕ} {N : Mat r} (D : Chains N) (hr : ∀ σ : ℂ ≃+* ℂ, σ.mapMatrix N = N)

def correction (A : ℂ → Mat r) (n : ℕ) :=
  (D.change hr n).l * (A (axis n) * (A 0)⁻¹) * (D.change hr n).v

theorem correction_eq {A : ℂ → Mat r} (h : (A 0).det ≠ 0) (n : ℕ) :
    D.correction hr A n * ((D.change hr n).l * A 0) = (D.change hr n).l * A (axis n) := by
  let T := D.change hr n
  unfold correction
  rw [mul_assoc,← mul_assoc T.v,T.vl,one_mul,mul_assoc,mul_assoc,
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h),mul_one]

theorem correction_limit {A : ℂ → Mat r} (hA : AnalyticAt ℂ A 0) (h : (A 0).det ≠ 0) :
    Tendsto (D.correction hr A) atTop (𝓝 1) := by
  let M := fun n => dslope A 0 (axis n) * (A 0)⁻¹
  have hmul : Continuous (fun T : Mat r => T * (A 0)⁻¹) := continuous_id.matrix_mul continuous_const
  have hm : Tendsto M atTop (𝓝 (dslope A 0 0 * (A 0)⁻¹)) :=
    (hmul.tendsto _).comp ((continuousAt_dslope_same.mpr hA.differentiableAt).tendsto.comp
      (axis_zero.mono_right nhdsWithin_le_nhds))
  have he (n) : D.correction hr A n = 1 + axis n • ((D.change hr n).l * M n * (D.change hr n).v) := by
    have he' := sub_smul_dslope A 0 (axis n)
    rw [sub_zero] at he'
    unfold correction
    rw [show A (axis n) = A 0 + axis n • dslope A 0 (axis n) from by rw [he']; abel,
      add_mul,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h),mul_add,mul_one,add_mul,(D.change hr n).lv,
      smul_mul_assoc,mul_smul_comm,smul_mul_assoc]
  have ht : Tendsto (fun n => axis n • ((D.change hr n).l * M n * (D.change hr n).v)) atTop (𝓝 0) := by
    apply D.tendsto_matrix
    intro i
    rw [zero_mulVec]
    apply D.tendsto_coord
    intro j
    have hs := ((D.B.coord j).continuous_of_finiteDimensional.tendsto _).comp
      (tendsto_action hm (tendsto_const_nhds (x := D.B i)))
    have hl := (axis_decay (D.grade j-D.grade i)).mul hs
    rw [zero_mul] at hl
    rw [map_zero]
    refine hl.congr' (Eventually.of_forall fun n => ?_)
    simp only [Function.comp_apply,smul_mulVec,← mulVec_mulVec,change,dilation,D.graded_basis,
      mulVec_smul,map_smul,D.graded_coord,smul_eq_mul]
    rw [zpow_sub₀ (radius_ne n),_root_.inv_zpow,div_eq_mul_inv]
    ring
  rw [funext he]
  simpa only [add_zero] using ht.const_add 1

end
end ZilberPink.Coordinates.WeightEstimate.Chains
