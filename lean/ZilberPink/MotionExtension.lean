import ZilberPink.MotionDifferential
import ZilberPink.SchottkyMotion

/-!
# Extending the infinitesimal motion of a finite subset of the plane
-/

namespace ZilberPink.Energy.Motion

open Function Set Filter
open scoped Topology
noncomputable section

variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] (p : ι ↪ ℂ)

variable (u : ι → ℂ)

def Extends (u : ι → ℂ) (C : ℝ) : Prop :=
  ∃ (W S : ℂ → ℂ) (M : ℝ), ContDiff ℝ 1 W ∧ (∀ i, W (p i) = u i) ∧
    ∀ x v, ‖v‖ ≤ 1 → ‖fderiv ℝ W x v‖ ≤ M ∧ ‖fderiv ℝ W x v - S x*v‖ ≤ C

theorem extends_of_consistent (h : Consistent p (secant p u)) : Extends p u (limitCost ι) := by
  obtain ⟨M,hM⟩ := bounded_interpolate p (secant p u)
  refine ⟨field p u,slope p u,limitCost ι + M,smooth_field ..,field_center p u,fun x v hv => ?_⟩
  have hd := norm_distortion p u h hv x
  have hb : ‖slope p u x * v‖ ≤ M := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hv).trans (hM x)
  exact ⟨by linarith only [hd,hb,norm_sub_norm_le (fderiv ℝ (field p u) x v) (slope p u x*v)],hd⟩

omit [Fintype ι] [Nonempty ι] [DecidableEq ι] in
theorem Extends.scale {p : ι ↪ ℂ} {u : ι → ℂ} {C : ℝ} (h : Extends p u C) (a : ℂ) :
    Extends p (fun i => a * u i) (‖a‖*C) := by
  obtain ⟨W,S,M,hW,he,hb⟩ := h
  refine ⟨fun x => a*W x,fun x => a*S x,‖a‖*M,contDiff_const.mul hW,
    fun i => congrArg (a * ·) (he i),fun x v hv => ?_⟩
  have ht := ((hW.differentiable one_ne_zero x).hasFDerivAt.const_mul a).fderiv
  rw [ht]
  change ‖a * fderiv ℝ W x v‖ ≤ _ ∧ ‖a * fderiv ℝ W x v - a*S x*v‖ ≤ _
  rw [mul_assoc,← mul_sub,norm_mul,norm_mul]
  exact ⟨mul_le_mul_of_nonneg_left (hb x v hv).1 (norm_nonneg _),
    mul_le_mul_of_nonneg_left (hb x v hv).2 (norm_nonneg _)⟩

theorem extends_unit {f : ℂ → ι → ℂ} (hf : ∀ i, DifferentiableOn ℂ (fun t => f t i) (Metric.ball 0 1))
    (hi : ∀ t ∈ Metric.ball (0:ℂ) 1, Injective (f t)) (hp : ∀ i, f 0 i = p i) :
    Extends p (fun i => deriv (fun t => f t i) 0) (320000*limitCost ι) := by
  have he := (extends_of_consistent p _ (consistent_deriv p hf hi hp)).scale 320000
  simpa only [mul_div_cancel₀ _ (by norm_num : (320000:ℂ) ≠ 0),
    show ‖(320000:ℂ)‖ = 320000 by norm_num] using he

end
end ZilberPink.Energy.Motion
