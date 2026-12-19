import ZilberPink.LegendreAutComparison

/-!
# Conjugating a comparison through the two differential frames
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates UpperCharts

open PlaneGraph
namespace Absolute

def slope (x : ℂ) : ℂ := (Patch.pick x).value x

def twist (σ : ℂ ≃+* ℂ) (x y : ℂ) (T : Mat 2) : Mat 2 :=
  PlaneGraph.frame (σ y) (σ y) * σ.toRingHom.mapMatrix (deRhamMap x y T) * (PlaneGraph.frame (σ x) (σ x))⁻¹

variable (σ : ℂ ≃+* ℂ) {x y : ℂ} (hx : x ∉ twice) (hy : y ∉ twice) (T : Mat 2)

theorem off (h : x ∉ twice) : σ x ∉ twice := by
  simp only [twice,Finset.mem_insert,Finset.mem_singleton,not_or] at h ⊢
  exact ⟨(map_ne_zero σ).mpr h.1,fun e => h.2 (σ.injective (e.trans (map_one σ).symm))⟩

include hx hy in
theorem comparison_twist : deRhamMap (σ x) (σ y) (twist σ x y T) = σ.toRingHom.mapMatrix (deRhamMap x y T) := by
  have hu := isUnit_iff_ne_zero.mpr (PlaneGraph.det_frame (off σ hx))
  have hv := isUnit_iff_ne_zero.mpr (PlaneGraph.det_frame (off σ hy))
  simp only [deRhamMap,twist,mul_assoc,Matrix.nonsing_inv_mul _ hu,mul_one,Matrix.nonsing_inv_mul_cancel_left _ _ hv]

include hx hy in
theorem det_twist : (twist σ x y T).det = σ T.det := by
  have he := congrArg Matrix.det (comparison_twist σ hx hy T)
  rw [det_deRhamMap (off σ hx) (off σ hy),← RingHom.map_det,det_deRhamMap hx hy] at he
  change _ = σ (T.det * (y*(1-y)) / (x*(1-x))) at he
  simp only [map_div₀,map_mul,map_sub,map_one] at he
  have hn (u : ℂ) (h : u ∉ twice) : σ u * (1-σ u) ≠ 0 := by
    have ht : σ u ≠ 0 ∧ σ u ≠ 1 := by simpa [twice] using off σ h
    exact mul_ne_zero ht.1 (sub_ne_zero.mpr ht.2.symm)
  exact mul_right_cancel₀ (hn y hy) ((div_left_inj' (hn x hx)).mp he)

include hx in
theorem trace_deRhamMap : (deRhamMap x x T).trace = T.trace := by
  rw [deRhamMap,Matrix.trace_mul_comm,← mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (PlaneGraph.det_frame hx)),one_mul]

include hx in
theorem trace_twist : (twist σ x x T).trace = σ T.trace := by
  rw [← trace_deRhamMap (off σ hx),comparison_twist σ hx hx,RingHom.mapMatrix_apply,← AddMonoidHom.map_trace,trace_deRhamMap hx]
  rfl

include hx in
theorem twist_one : twist σ x x 1 = 1 := by
  rw [twist,deRhamMap,mul_one,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (PlaneGraph.det_frame hx)),
    map_one,mul_one,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (PlaneGraph.det_frame (off σ hx)))]

theorem twist_add (U : Mat 2) : twist σ x y (T+U) = twist σ x y T + twist σ x y U := by
  simp only [twist,deRhamMap,mul_add,add_mul,map_add]

end Absolute
end
end ZilberPink.Legendre
