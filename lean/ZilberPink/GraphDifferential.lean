import ZilberPink.PeriodRank

/-!
# Differential of a flag frame in a moving marking

At a point where the marking is the identity, the frame derivative
in that marking is the original derivative minus the derivative of
the marking. The frame derivatives here are multiplied on the right
by the inverse frame at the center. A holomorphic parametrization
of the original frame enters by the chain rule.
-/

namespace ZilberPink.Coordinates

open Filter
open scoped Topology

variable {d s r : ℕ} {B Ψ : Vec d → Mat r} {S : Vec s → Mat r} {p : Vec d → Vec s}

/-- The frame derivative at the origin with values in endomorphisms
of the marked vector space. -/
noncomputable def frameDerivative (B : Vec d → Mat r) : Vec d →ₗ[ℂ] Mat r where
  toFun v := tangentMap B v * (B 0)⁻¹
  map_add' u v := by rw [map_add, add_mul]
  map_smul' c v := by simp

theorem frameDerivative_apply (B : Vec d → Mat r) (v : Vec d) :
    frameDerivative B v = tangent B v * (B 0)⁻¹ := rfl

/-- Product rule applied to the local factorization
`B = Ψ * (Ψ⁻¹ * B)`. Invertibility near the origin follows
from holomorphicity and the value of the marking there. -/
theorem tangent_moving_frame
    (hB : ∀ i j, AnalyticAt ℂ (fun t => B t i j) 0) (hB₀ : (B 0).det ≠ 0)
    (hΨ : ∀ i j, AnalyticAt ℂ (fun t => Ψ t i j) 0) (hΨ₀ : Ψ 0 = 1) (v : Vec d) :
    tangent (fun t => (Ψ t)⁻¹ * B t) v * (B 0)⁻¹ = tangent B v * (B 0)⁻¹ - tangent Ψ v := by
  let C := fun t => (Ψ t)⁻¹ * B t
  have hC₀ : C 0 = B 0 := by simp [C, hΨ₀]
  have hdet : (Ψ 0).det ≠ 0 := by simp [hΨ₀]
  have hC : ∀ i j, AnalyticAt ℂ (fun t => C t i j) 0 :=
    analytic_mul_frame (analytic_inverse_frame hΨ hdet) hB
  have he : B =ᶠ[𝓝 (0 : Vec d)] fun t => Ψ t * C t := by
    filter_upwards [(analytic_det_frame hΨ).continuousAt.eventually_ne hdet] with t ht
    unfold C
    rw [← mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ht), one_mul]
  have ht := tangent_congr_frame he v
  rw [tangent_mul_frame hΨ hC, hΨ₀, one_mul, hC₀] at ht
  change tangent C v * (B 0)⁻¹ = _
  rw [ht, add_mul, mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hB₀),
    mul_one, add_sub_cancel_right]

theorem tangent_comp_analytic
    (hS : ∀ i j, AnalyticAt ℂ (fun t => S t i j) 0)
    (hp : AnalyticAt ℂ p 0) (hp₀ : p 0 = 0) (v : Vec d) :
    tangent (S ∘ p) v = tangent S (fderiv ℂ p 0 v) := by
  ext i j
  have hd : DifferentiableAt ℂ (fun t => S t i j) (p 0) := by
    rw [hp₀]
    exact (hS i j).differentiableAt
  change fderiv ℂ ((fun t => S t i j) ∘ p) 0 v = _
  rw [fderiv_comp 0 hd hp.differentiableAt, hp₀]
  rfl

theorem tangent_moving_frame_comp
    (hS : ∀ i j, AnalyticAt ℂ (fun t => S t i j) 0) (hS₀ : (S 0).det ≠ 0)
    (hΨ : ∀ i j, AnalyticAt ℂ (fun t => Ψ t i j) 0) (hΨ₀ : Ψ 0 = 1)
    (hp : AnalyticAt ℂ p 0) (hp₀ : p 0 = 0) (v : Vec d) :
    tangent (fun t => (Ψ t)⁻¹ * S (p t)) v * (S 0)⁻¹ =
      frameDerivative S (fderiv ℂ p 0 v) - tangent Ψ v := by
  have hB : ∀ i j, AnalyticAt ℂ (fun t => (S ∘ p) t i j) 0 :=
    fun i j => (hS i j).comp_of_eq hp hp₀
  have hB₀ : ((S ∘ p) 0).det ≠ 0 := by simpa only [Function.comp_apply, hp₀] using hS₀
  simpa only [tangent_comp_analytic hS hp hp₀, Function.comp_apply, hp₀, frameDerivative_apply]
    using tangent_moving_frame hB hB₀ hΨ hΨ₀ v

/-- The identity as an equality of complex linear maps. -/
theorem frameDerivative_moving_comp
    (hS : ∀ i j, AnalyticAt ℂ (fun t => S t i j) 0) (hS₀ : (S 0).det ≠ 0)
    (hΨ : ∀ i j, AnalyticAt ℂ (fun t => Ψ t i j) 0) (hΨ₀ : Ψ 0 = 1)
    (hp : AnalyticAt ℂ p 0) (hp₀ : p 0 = 0) :
    frameDerivative (fun t => (Ψ t)⁻¹ * S (p t)) =
      (frameDerivative S).comp (fderiv ℂ p 0).toLinearMap - tangentMap Ψ := by
  apply LinearMap.ext
  intro v
  change tangent (fun t => (Ψ t)⁻¹ * S (p t)) v * ((Ψ 0)⁻¹ * S (p 0))⁻¹ =
    frameDerivative S (fderiv ℂ p 0 v) - tangent Ψ v
  rw [hΨ₀, hp₀, inv_one, one_mul]
  exact tangent_moving_frame_comp hS hS₀ hΨ hΨ₀ hp hp₀ v

end ZilberPink.Coordinates
