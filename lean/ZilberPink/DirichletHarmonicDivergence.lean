import ZilberPink.DirichletTension

/-!
# Divergence of the real logarithmic derivatives
-/

namespace ZilberPink.Energy.Dirichlet.Comparison

open Matrix Filter Hermitian Set
open scoped Topology Matrix.Norms.Frobenius ComplexOrder
noncomputable section

variable {r : ℕ} {H : ℂ → Mat r} {z : ℂ}

def vel (H : ℂ → Mat r) (v : ℂ) := H⁻¹ * D v H

theorem smooth_vel (h : MetricGerm H z) (v : ℂ) : Smooth (vel H v) z := h.inverse.mul (h.smooth.D v)

theorem tension_eq (h : MetricGerm H z) :
    tension H z = D 1 (vel H 1) z + D Complex.I (vel H Complex.I) z := by
  have h₁ := smooth_vel h 1
  have h₂ := smooth_vel h Complex.I
  have he : tension H z = (1/2 : ℂ) • (W (bar hol) (speed H hol) z + W hol (speed H (bar hol)) z) := by
    calc
      _ = (1/2 : ℂ) • (cov H (bar hol) (speed H hol) z + cov H hol (speed H (bar hol)) z) := by
        rw [torsion h hol (bar hol),tension]
        module
      _ = _ := by rw [cov_apply,cov_apply]; module
  have ha : speed H hol = vel H 1 - Complex.I • vel H Complex.I := funext (speed_hol H)
  have hb : speed H (bar hol) = vel H 1 + Complex.I • vel H Complex.I := funext (speed_anti H)
  rw [he,ha,hb,W_sub _ h₁ (h₂.scale _),W_add _ h₁ (h₂.scale _),
    W_scale _ _ h₂,W_scale _ _ h₂]
  simp only [W,bar,hol,neg_neg,Pi.add_apply,Pi.smul_apply,D,map_neg,smul_neg,smul_add,
    smul_smul,Complex.I_mul_I,neg_one_smul]
  module

end
end ZilberPink.Energy.Dirichlet.Comparison
