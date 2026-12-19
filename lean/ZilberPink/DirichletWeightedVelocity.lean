import ZilberPink.DirichletWeightedMesh
import ZilberPink.DirichletWeightedEstimate

/-!
# The weighted tension in real coordinates
-/

namespace ZilberPink.Energy.Dirichlet.Weighted

open Matrix Hermitian Filter
open scoped Topology ComplexOrder Matrix.Norms.Frobenius
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {r : ℕ} {H K : E → Mat r} {x : E}

def velocity (H : E → Mat r) (v : E) := H⁻¹ * D v H

theorem speed_velocity (H : E → Mat r) (v : E × E) :
    speed H v = velocity H v.1 + Complex.I • velocity H v.2 := by
  funext z
  simp only [speed,velocity,W,Pi.mul_apply,Pi.add_apply,Pi.smul_apply,mul_add,mul_smul_comm]

theorem speed_bar_velocity (H : E → Mat r) (v : E × E) :
    speed H (bar v) = velocity H v.1 - Complex.I • velocity H v.2 := by
  rw [speed_velocity]
  funext z
  simp only [bar,velocity,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,D,map_neg,mul_neg,smul_neg,sub_eq_add_neg]

theorem D_mul (h : Smooth H x) (k : Smooth K x) (v : E) :
    D v (H*K) x = H x * D v K x + D v H x * K x :=
  DFunLike.congr_fun (h.diff.hasFDerivAt.mul' k.diff.hasFDerivAt).fderiv v

theorem D_inverse (h : MetricGerm H x) (v : E) :
    D v H⁻¹ x = -(velocity H v x * (H x)⁻¹) := by
  simpa only [W,speed,Pi.mul_apply,Pi.inv_apply,Pi.add_apply,Pi.smul_apply,D,map_zero,smul_zero,add_zero,velocity] using W_inverse h (v,0)

theorem D_velocity (h : MetricGerm H x) (v : E) :
    D v (velocity H v) x = (H x)⁻¹ * D v (D v H) x - velocity H v x * velocity H v x := by
  rw [velocity,D_mul h.inverse (h.smooth.D v),D_inverse h]
  simp only [velocity,Pi.mul_apply,Pi.inv_apply,mul_assoc,neg_mul,sub_eq_add_neg]

theorem DD_inverse (h : MetricGerm H x) (v : E) :
    D v (D v H⁻¹) x =
      ((2:ℝ) • (velocity H v x * velocity H v x) - (H x)⁻¹ * D v (D v H) x) * (H x)⁻¹ := by
  have he : D v H⁻¹ =ᶠ[𝓝 x] -(velocity H v * H⁻¹) := h.near.mono fun _ hy => D_inverse hy v
  have hd : D v (D v H⁻¹) x = -D v (velocity H v * H⁻¹) x := by
    have hh : Smooth (velocity H v * H⁻¹) x := (h.inverse.mul (h.smooth.D v)).mul h.inverse
    exact DFunLike.congr_fun (hh.diff.hasFDerivAt.neg.congr_of_eventuallyEq he).fderiv v
  have hs : Smooth (velocity H v) x := h.inverse.mul (h.smooth.D v)
  rw [hd,D_mul hs h.inverse,D_velocity h,D_inverse h]
  simp only [Pi.inv_apply,mul_neg,sub_mul,smul_mul_assoc,mul_assoc]
  module

theorem tau_velocity (h : MetricGerm H x) (v : E × E) :
    tau H v x = D v.1 (velocity H v.1) x + D v.2 (velocity H v.2) x := by
  have hs (w : E) : Smooth (velocity H w) x := h.inverse.mul (h.smooth.D w)
  have he : tau H v x = (1/2 : ℂ) • (W (bar v) (speed H v) x + W v (speed H (bar v)) x) := by
    calc
      _ = (1/2 : ℂ) • (cov H (bar v) (speed H v) x + cov H v (speed H (bar v)) x) := by
        rw [torsion h v (bar v),tau]
        module
      _ = _ := by rw [cov_apply,cov_apply]; module
  rw [he,speed_bar_velocity,speed_velocity,W_sub _ (hs _) ((hs _).scale _),W_add _ (hs _) ((hs _).scale _),
    W_scale _ _ (hs _),W_scale _ _ (hs _)]
  simp only [W,bar,Pi.add_apply,Pi.smul_apply,D,map_neg,smul_neg,smul_add,smul_smul,Complex.I_mul_I,neg_one_smul]
  module

theorem residual_velocity (h : MetricGerm H x) (v : E × E) (c : ℂ) :
    residual c H v x = D v.1 (velocity H v.1) x + D v.2 (velocity H v.2) x +
      (2*c.re) • velocity H v.1 x + (2*c.im) • velocity H v.2 x := by
  have ha : star c + c = ((2*c.re:ℝ):ℂ) := by
    apply Complex.ext <;> simp
    ring
  have hb : star c * Complex.I - c * Complex.I = ((2*c.im:ℝ):ℂ) := by
    apply Complex.ext <;> simp
    ring
  rw [residual,tau_velocity h,speed_bar_velocity,speed_velocity]
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_add,smul_sub,smul_smul]
  have he (a : ℝ) (A : Mat r) : a • A = (a:ℂ) • A := (IsScalarTower.algebraMap_smul ℂ a A).symm
  rw [he,he,← ha,← hb,add_smul,sub_smul]
  abel

end
end ZilberPink.Energy.Dirichlet.Weighted
