import ZilberPink.DirichletDistanceEstimate

/-!
# Second variation of relative trace at coincidence
-/

namespace ZilberPink.Energy.Dirichlet.TraceDistance

open Matrix Hermitian Comparison Filter
open scoped ComplexOrder Matrix.Norms.Frobenius Topology
noncomputable section

variable {r : ℕ} {H K : ℂ → Mat r} {z : ℂ}

private theorem dd_add {f g : ℂ → ℝ} (hf : Smooth f z) (hg : Smooth g z) (v : ℂ) :
    D v (D v (f+g)) z = D v (D v f) z + D v (D v g) z := by
  have he : D v (f+g) =ᶠ[𝓝 z] D v f + D v g := by
    filter_upwards [hf.near,hg.near] with y hy ht
    exact DFunLike.congr_fun (hy.diff.hasFDerivAt.add ht.diff.hasFDerivAt).fderiv v
  rw [D,he.fderiv_eq]
  exact DFunLike.congr_fun ((hf.D v).diff.hasFDerivAt.add (hg.D v).diff.hasFDerivAt).fderiv v

theorem dd_Q_eq (h : MetricGerm H z) (k : MetricGerm K z) (he : H z = K z) (v : ℂ) :
    D v (D v (Q H K)) z = 2 * cartanSq (K z) (D v H z - D v K z) := by
  have h₁ : gapVel K H v z = (K z)⁻¹ * (D v H z - D v K z) := by
    simp only [gapVel,vel,Pi.sub_apply,Pi.mul_apply,Pi.inv_apply,he,mul_sub]
  have h₂ : gapVel H K v z = -gapVel K H v z := by simp [gapVel,neg_sub]
  have ha : pair (K z) (K z) (gapVel K H v z) (gapVel K H v z) =
      cartanSq (K z) (D v H z - D v K z) := by
    rw [h₁,pair,conjTranspose_mul,k.positive.self_of_nhds.inv.isHermitian.eq,
      ((hermitian_D h v).sub (hermitian_D k v)).eq,cartanSq_hermitian _ _ ((hermitian_D h v).sub (hermitian_D k v)),pow_two]
    simp only [mul_assoc,nonsing_inv_mul _ k.unit,one_mul]
  have hb : pair (H z) (K z) (gapVel H K v z) (gapVel H K v z) =
      cartanSq (K z) (D v H z - D v K z) := by
    rw [← ha,he,h₂]
    simp only [pair,conjTranspose_neg,mul_neg,neg_mul,neg_neg]
  rw [Q,dd_add (smooth_part h k) (smooth_part k h),dd_part h k,dd_part k h,hb,he,ha]
  simp only [ratio,Pi.mul_apply,Pi.inv_apply,he,mul_sub,trace_sub,Complex.sub_re]
  ring

theorem q_le_of_delta_le {A B : Mat r} (hr : 0 < r) (h : A.PosDef) (k : B.PosDef) {C : ℝ}
    (he : delta A B ≤ C) : q A B ≤ 2*r * Real.cosh C := by
  have hp : 0 < 2*(r:ℝ) := by positivity
  have hq : 1 ≤ q A B / (2*r) := (one_le_div hp).mpr (le_q h k)
  have hC : 0 ≤ C := (delta_nonneg hr h k).trans he
  have ht : Real.arcosh (q A B / (2*r)) ≤ Real.arcosh (Real.cosh C) := by
    rwa [Real.arcosh_cosh hC]
  rw [mul_comm (2*(r:ℝ))]
  exact (div_le_iff₀ hp).mp ((Real.arcosh_le_arcosh (zero_lt_one.trans_le hq) (Real.cosh_pos _)).mp ht)

end
end ZilberPink.Energy.Dirichlet.TraceDistance
