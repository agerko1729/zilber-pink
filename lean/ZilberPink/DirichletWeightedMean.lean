import ZilberPink.DirichletWeightedVelocity

/-!
# The arithmetic and harmonic means in a metric trial

Their midpoint has zero first derivative in the mesh size.
Its acceleration realizes the weighted parameter tension.
-/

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
