import ZilberPink.DirichletDerivatives
import Mathlib.Tactic.Module

/-!
# The metric connection in a flat frame

The logarithmic derivative is H⁻¹ dH. In these coordinates
the connection adds half its commutator, and the curvature
is minus a quarter of the double commutator.
-/

namespace ZilberPink.Energy.Dirichlet

open Filter Matrix Hermitian
open scoped Topology Matrix.Norms.Frobenius ComplexOrder

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℕ}
  {x : E} {H F : E → Mat r}

structure MetricGerm (H : E → Mat r) (x : E) : Prop where
  smooth : Smooth H x
  inverse : Smooth H⁻¹ x
  positive : ∀ᶠ y in 𝓝 x, (H y).PosDef

theorem MetricGerm.near (h : MetricGerm H x) : ∀ᶠ y in 𝓝 x, MetricGerm H y := by
  filter_upwards [h.smooth.near,h.inverse.near,eventually_eventually_nhds.mpr h.positive] with y h₁ h₂ h₃
  exact ⟨h₁,h₂,h₃⟩

theorem MetricGerm.unit (h : MetricGerm H x) : IsUnit (H x).det :=
  (isUnit_iff_isUnit_det _).mp h.positive.self_of_nhds.isUnit

def speed (H : E → Mat r) (v : E × E) : E → Mat r := H⁻¹ * W v H

def cov (H : E → Mat r) (v : E × E) (F : E → Mat r) : E → Mat r :=
  W v F + (1/2 : ℂ) • (speed H v * F - F * speed H v)

variable (h : MetricGerm H x) (v w : E × E)

theorem cov_apply : cov H v F x = W v F x + (1/2 : ℂ) • (speed H v x * F x - F x * speed H v x) := rfl

include h in
theorem MetricGerm.speed : Smooth (speed H v) x := h.inverse.mul (h.smooth.W v)

include h in
theorem MetricGerm.cov (hf : Smooth F x) : Smooth (cov H v F) x :=
  (hf.W v).add ((((h.speed v).mul hf).sub (hf.mul (h.speed v))).scale _)

include h in
theorem W_inverse : W v H⁻¹ x = -(speed H v x * (H x)⁻¹) := by
  have he : H⁻¹ * H =ᶠ[𝓝 x] fun _ => 1 := h.near.mono fun _ hh => nonsing_inv_mul _ hh.unit
  have hz := W_congr v he
  rw [W_mul v h.inverse h.smooth,W_const] at hz
  change W v H⁻¹ x * H x + speed H v x = 0 at hz
  have hd := congrArg (fun A => A * (H x)⁻¹) (eq_neg_of_add_eq_zero_left hz)
  simpa only [mul_assoc,mul_nonsing_inv _ h.unit,mul_one,neg_mul] using hd

include h in
theorem W_speed : W v (speed H w) x =
    (H x)⁻¹ * W v (W w H) x - speed H v x * speed H w x := by
  rw [speed,W_mul v h.inverse (h.smooth.W w),W_inverse h v,neg_mul,mul_assoc]
  change -(speed H v x * speed H w x) + (H x)⁻¹ * W v (W w H) x =
    (H x)⁻¹ * W v (W w H) x - speed H v x * speed H w x
  abel

include h in
theorem cov_speed : cov H v (speed H w) x =
    (H x)⁻¹ * W v (W w H) x - (1/2 : ℂ) • (speed H v x * speed H w x + speed H w x * speed H v x) := by
  rw [cov_apply,W_speed h]
  module

include h in
theorem torsion : cov H v (speed H w) x = cov H w (speed H v) x := by
  rw [cov_speed h,cov_speed h,W_comm v w h.smooth,add_comm (speed H v x * speed H w x)]

include h in
theorem W_cov (hf : Smooth F x) :
    W v (cov H w F) x = W v (W w F) x + (1/2 : ℂ) •
      (W v (speed H w) x * F x + speed H w x * W v F x -
       (W v F x * speed H w x + F x * W v (speed H w) x)) := by
  have ha := (h.speed w).mul hf
  have hb := hf.mul (h.speed w)
  rw [cov,W_add v (hf.W w) ((ha.sub hb).scale _),W_scale v _ (ha.sub hb),W_sub v ha hb,
    W_mul v (h.speed w) hf,W_mul v hf (h.speed w)]

def bracket (A B : Mat r) := A * B - B * A

include h in
theorem curvature (hf : Smooth F x) :
    cov H v (cov H w F) x = cov H w (cov H v F) x -
      (1/4 : ℂ) • bracket (bracket (speed H v x) (speed H w x)) (F x) := by
  simp only [cov_apply,W_cov h v w hf,W_cov h w v hf,W_speed h,W_comm v w h.smooth,
    W_comm v w hf,bracket,add_mul,mul_add,sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,mul_assoc]
  module

end
end ZilberPink.Energy.Dirichlet
