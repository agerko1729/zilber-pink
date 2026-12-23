import ZilberPink.DirichletWeightedMesh
import ZilberPink.DirichletWeightedEstimate

/-!
# The arithmetic and harmonic means in a metric trial

Their midpoint has zero first derivative in the mesh size.
Its acceleration realizes the weighted parameter tension.
-/

/-!
## The weighted tension in real coordinates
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

/-! ## Derivatives of the averages -/

namespace ZilberPink.Energy.Dirichlet.Weighted

open Matrix Hermitian Filter
open scoped Topology ComplexOrder Matrix.Norms.Frobenius
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {r : ℕ} {H : E → Mat r} {x : E}

def arithmetic (c : ℂ) (v : E × E) (H : E → Mat r) := mesh c.re 0 c.im 0 v.1 v.2 H

def average (c : ℂ) (v : E × E) (H : E → Mat r) :=
  (1/2:ℝ) • (arithmetic c v H + (arithmetic c v H⁻¹)⁻¹)

theorem inverse_metric (h : MetricGerm H x) : MetricGerm H⁻¹ x :=
  .of_smooth h.inverse (h.positive.mono fun _ hy => hy.inv)

theorem arithmetic_metric (h : MetricGerm H x) (c : ℂ) (v : E × E) :
    MetricGerm (arithmetic c v H) (0,x) := by
  have he (a : ℝ) (w : E) : ∀ᶠ p in 𝓝 (0,x), (branch a 0 w H p).PosDef := by
    have ht := (show Continuous (fun p : ℝ × E => p.2 + p.1 • w) by fun_prop).tendsto (0,x)
    simp only [zero_smul,add_zero] at ht
    have hk := (show Continuous (fun p : ℝ × E => 1 + a*p.1) by fun_prop).continuousAt (x := (0,x))
    filter_upwards [ht.eventually h.positive,hk.eventually (lt_mem_nhds (by simp : (0:ℝ)<1+a*0))] with p hp hq
    simpa only [branch,zero_mul,add_zero] using hp.smul hq
  refine .of_smooth (smooth_mesh h.smooth _ _ _ _ _ _) ?_
  filter_upwards [he c.re v.1,he (-c.re) (-v.1),he c.im v.2,he (-c.im) (-v.2)] with p ha hb hc hd
  exact ((ha.add hb).add (hc.add hd)).smul (by norm_num : (0:ℝ) < 1/4)

theorem average_metric (h : MetricGerm H x) (c : ℂ) (v : E × E) :
    MetricGerm (average c v H) (0,x) := by
  have ha := arithmetic_metric h c v
  have hb := arithmetic_metric (inverse_metric h) c v
  refine .of_smooth ((ha.smooth.add hb.inverse).mono fun _ hy => hy.const_smul (1/2:ℝ)) ?_
  exact (ha.positive.and hb.positive).mono fun _ hy => (hy.1.add hy.2.inv).smul (by norm_num : (0:ℝ)<1/2)

theorem arithmetic_zero (c : ℂ) (v : E × E) (H : E → Mat r) (x : E) :
    arithmetic c v H (0,x) = H x := mesh_zero _ _ _ _ _ _ _ _

theorem average_zero (h : MetricGerm H x) (c : ℂ) (v : E × E) :
    average c v H (0,x) = H x := by
  simp only [average,Pi.smul_apply,Pi.add_apply,Pi.inv_apply,arithmetic_zero,nonsing_inv_nonsing_inv _ h.unit]
  module

theorem arithmetic_deriv (h : Smooth H x) (c : ℂ) (v : E × E) :
    D (1,0) (arithmetic c v H) (0,x) = 0 ∧
    D (1,0) (D (1,0) (arithmetic c v H)) (0,x) =
      (1/2:ℝ) • (D v.1 (D v.1 H) x + D v.2 (D v.2 H) x) + c.re • D v.1 H x + c.im • D v.2 H x := by
  simpa only [arithmetic,add_zero,zero_smul] using mesh_deriv h c.re 0 c.im 0 v.1 v.2

theorem D_average (h : MetricGerm H x) (c : ℂ) (v : E × E) :
    D (1,0) (average c v H) (0,x) = 0 := by
  have ha := arithmetic_metric h c v
  have hb := arithmetic_metric (inverse_metric h) c v
  rw [average,D_smul_real (ha.smooth.add hb.inverse),D_add_smooth ha.smooth hb.inverse,
    (arithmetic_deriv h.smooth c v).1,D_inverse hb,velocity,Pi.mul_apply,(arithmetic_deriv h.inverse c v).1]
  simp only [mul_zero,zero_mul,neg_zero,add_zero,smul_zero]

theorem DD_average (h : MetricGerm H x) (c : ℂ) (v : E × E) :
    (H x)⁻¹ * D (1,0) (D (1,0) (average c v H)) (0,x) = (1/2:ℝ) • residual c H v x := by
  have ha := arithmetic_metric h c v
  have hb := arithmetic_metric (inverse_metric h) c v
  have hv : velocity (arithmetic c v H⁻¹) (1,0) (0,x) = 0 := by
    rw [velocity,Pi.mul_apply,(arithmetic_deriv h.inverse c v).1,mul_zero]
  rw [average,DD_smul_real (ha.smooth.add hb.inverse),DD_add_smooth ha.smooth hb.inverse,
    DD_inverse hb,hv,mul_zero,smul_zero,zero_sub,arithmetic_zero,Pi.inv_apply,nonsing_inv_nonsing_inv _ h.unit,
    (arithmetic_deriv h.smooth c v).2,(arithmetic_deriv h.inverse c v).2,residual_velocity h]
  rw [DD_inverse h v.1,DD_inverse h v.2,D_velocity h v.1,D_velocity h v.2]
  simp only [D_inverse h,velocity,Pi.mul_apply,Pi.inv_apply,
    mul_add,mul_sub,mul_neg,add_mul,sub_mul,neg_mul,mul_smul_comm,smul_mul_assoc,mul_assoc,
    ← mul_assoc (H x)⁻¹ (H x),nonsing_inv_mul _ h.unit,one_mul,mul_one]
  module

end
end ZilberPink.Energy.Dirichlet.Weighted
