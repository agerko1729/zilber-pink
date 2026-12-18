import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Topology.ContinuousMap.Units
import ZilberPink.AnalyticFunctionSpace

/-!
# Analytic dependence of the boundary data in Cauchy's formula
-/

namespace ZilberPink.Coordinates.Weierstrass

open Filter Metric
open scoped Topology Classical

noncomputable section

abbrev Boundary (r : ℝ) := ↥(sphere (0 : ℂ) r)

def coordinate (r : ℝ) : C(Boundary r, ℂ) := ⟨Subtype.val, continuous_subtype_val⟩

variable {r : ℝ}

private def extend (h : C(Boundary r, ℂ)) (z : ℂ) : ℂ :=
  if hz : z ∈ sphere 0 r then h ⟨z, hz⟩ else 0

private theorem extend_on (h : C(Boundary r, ℂ)) {z : ℂ} (hz : z ∈ sphere 0 r) :
    extend h z = h ⟨z, hz⟩ := dif_pos hz

private theorem integrable (hr : 0 ≤ r) (h : C(Boundary r, ℂ)) :
    CircleIntegrable (extend h) 0 r := by
  apply ContinuousOn.circleIntegrable hr
  rw [continuousOn_iff_continuous_restrict]
  exact h.continuous.congr (fun z => (extend_on h z.property).symm)

private def boundaryIntegral (hr : 0 ≤ r) : C(Boundary r, ℂ) →ₗ[ℂ] ℂ where
  toFun h := (2 * Real.pi * Complex.I : ℂ)⁻¹ • circleIntegral (extend h) 0 r
  map_add' h k := by
    have he : extend (h + k) = fun z => extend h z + extend k z := by
      funext z
      by_cases hz : ‖z‖ = r <;> simp [extend, hz]
    rw [he, circleIntegral.integral_add (integrable hr h) (integrable hr k), smul_add]
  map_smul' c h := by
    have he : extend (c • h) = fun z => c • extend h z := by
      funext z
      by_cases hz : ‖z‖ = r <;> simp [extend, hz]
    rw [he, circleIntegral.integral_smul, RingHom.id_apply, smul_comm]

/-- The circle integral divided by `2πi`, in the supremum norm. -/
def cauchyIntegral (hr : 0 ≤ r) : C(Boundary r, ℂ) →L[ℂ] ℂ :=
  (boundaryIntegral hr).mkContinuous r fun h =>
    circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hr fun z hz => by
      rw [extend_on h hz]
      exact h.norm_coe_le_norm _

private theorem boundary_sub_ne_zero (w : Boundary r) {z : ℂ} (hz : ‖z‖ < r) :
    w.val - z ≠ 0 := by
  have hw : ‖w.val‖ = r := by simp
  exact sub_ne_zero.mpr fun he => hz.ne (he ▸ hw)

theorem isUnit_coordinate_sub {z : ℂ} (hz : ‖z‖ < r) :
    IsUnit (coordinate r - z • 1) := by
  apply (ContinuousMap.isUnit_iff_forall_ne_zero _).mpr
  intro w
  simpa [coordinate] using boundary_sub_ne_zero w hz

theorem isUnit_coordinate (hr : 0 < r) : IsUnit (coordinate r) := by
  simpa using isUnit_coordinate_sub (z := 0) (by simpa using hr)

/-- Cauchy's formula using the continuous function on the boundary. -/
theorem boundary_formula (hr : 0 ≤ r) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (closedBall 0 r)) {z : ℂ} (hz : ‖z‖ < r)
    (h : C(Boundary r, ℂ)) (hh : ∀ w, h w = f w.val) :
    f z = cauchyIntegral hr (h * Ring.inverse (coordinate r - z • 1)) := by
  let g := h * Ring.inverse (coordinate r - z • 1)
  have he : g * (coordinate r - z • 1) = h := by
    rw [show g = _ from rfl, mul_assoc, Ring.inverse_mul_cancel _ (isUnit_coordinate_sub hz), mul_one]
  have hv : Set.EqOn (extend g) (fun w => (w - z)⁻¹ • f w) (sphere 0 r) := by
    intro w hw
    have hw' := congrArg (fun k : C(Boundary r, ℂ) => k ⟨w, hw⟩) he
    change extend g w = (w - z)⁻¹ • f w
    rw [extend_on _ hw, smul_eq_mul, ← div_eq_inv_mul]
    apply (eq_div_iff (boundary_sub_ne_zero ⟨w, hw⟩ hz)).mpr
    simpa [coordinate, hh] using hw'
  change f z = (2 * Real.pi * Complex.I : ℂ)⁻¹ • circleIntegral (extend g) 0 r
  rw [circleIntegral.integral_congr hr hv]
  exact ((hf.mono closure_ball_subset_closedBall).diffContOnCl.two_pi_i_inv_smul_circleIntegral_sub_inv_smul
    (by simpa using hz)).symm

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

private def param (r : ℝ) : E →L[ℂ] C(Boundary r, E × ℂ) where
  toFun t := ContinuousMap.const _ (t, 0)
  map_add' t u := by ext <;> simp
  map_smul' c t := by ext <;> simp
  cont := by fun_prop

/-- A germ has a Cauchy representation on a fixed circle. Its boundary
values depend analytically on the remaining variables in the supremum norm. -/
theorem exists_boundary {f : E × ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    ∃ (r : ℝ) (hr : 0 < r) (H : E → C(Boundary r, ℂ)),
      AnalyticAt ℂ H 0 ∧ ∀ t z, ‖t‖ ≤ r → ‖z‖ < r →
        f (t, z) = cauchyIntegral hr.le (H t * Ring.inverse (coordinate r - z • 1)) := by
  obtain ⟨r, hr, hf', h⟩ := exists_analytic_pointwise hf
  obtain ⟨φ, hφ⟩ := h (Boundary r)
  let w : C(Boundary r, E × ℂ) := ⟨fun z => (0, z.val), continuous_const.prodMk continuous_subtype_val⟩
  let v := fun t : E => param r t + w
  have hv (t : E) (z : Boundary r) : v t z = (t, z.val) := by simp [v, param, w]
  have hb (t : E) (ht : ‖t‖ ≤ r) : ‖v t‖ ≤ r := by
    apply (ContinuousMap.norm_le _ hr.le).mpr
    intro z
    rw [hv]
    exact max_le ht (show ‖z.val‖ ≤ r by simp)
  have ha : AnalyticAt ℂ v 0 := ((param (E := E) r).analyticAt 0).add analyticAt_const
  refine ⟨r, hr, φ ∘ v, (hφ _ (hb 0 (by simpa using hr.le))).1.comp ha, fun t z ht hz => ?_⟩
  have hd : DifferentiableOn ℂ (fun z => f (t, z)) (closedBall 0 r) := by
    intro y hy
    have hty : (t, y) ∈ closedBall 0 r := by
      rw [mem_closedBall, dist_zero_right]
      exact max_le ht (by simpa using hy)
    have hy' : AnalyticAt ℂ (fun z : ℂ => (t, z)) y := analyticAt_const.prod analyticAt_id
    exact ((hf' _ hty).comp_of_eq hy' rfl).differentiableAt.differentiableWithinAt
  apply boundary_formula hr.le hd hz
  intro y
  rw [Function.comp_apply, (hφ _ (hb t ht)).2, hv]

end
end ZilberPink.Coordinates.Weierstrass
