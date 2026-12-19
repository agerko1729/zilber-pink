import ZilberPink.DirichletBochnerMaximum
import Mathlib.Analysis.SpecialFunctions.Arcosh

/-!
# A scalar transformation of the Laplacian
-/

namespace ZilberPink.Energy.Dirichlet.TraceDistance

open Filter Set
open scoped Topology ContDiff
noncomputable section

variable {f g : ℂ → ℝ} {z : ℂ} {a : ℝ}

def potential (a : ℝ) (f : ℂ → ℝ) (z : ℂ) := Real.arcosh (f z / a)

theorem continuous_potential (h : ContinuousAt f z) (ha : 0 < a) (hf : a ≤ f z) :
    ContinuousAt (potential a f) z := by
  have hp : 0 < f z / a := div_pos (ha.trans_le hf) ha
  have hh := h.div_const a
  exact (hh.add ((hh.pow 2).sub continuousAt_const).sqrt).log
    (show f z / a + Real.sqrt ((f z / a)^2 - 1) ≠ 0 from (add_pos_of_pos_of_nonneg hp (Real.sqrt_nonneg _)).ne')

theorem smooth_potential (h : Smooth f z) (ha : 0 < a) (hf : a < f z) :
    Smooth (potential a f) z := by
  filter_upwards [h,h.at.continuousAt.eventually (eventually_gt_nhds hf)] with y hy hh
  have hu : 1 < f y / a := (one_lt_div ha).mpr hh
  exact (Real.contDiffAt_arcosh hu).comp y (hy.div_const a)

theorem d_change (h : Smooth g z) (he : f =ᶠ[𝓝 z] fun x => a * Real.cosh (g x)) (v : ℂ) :
    D v f z = a * Real.sinh (g z) * D v g z := by
  have hh := (((Real.hasDerivAt_cosh (g z)).const_mul a).comp_hasFDerivAt z h.diff.hasFDerivAt)
  exact DFunLike.congr_fun (hh.congr_of_eventuallyEq he).fderiv v

theorem dd_change (h : Smooth g z) (he : f =ᶠ[𝓝 z] fun x => a * Real.cosh (g x)) (v : ℂ) :
    D v (D v f) z = a * Real.sinh (g z) * D v (D v g) z + f z * (D v g z)^2 := by
  have hg : D v f =ᶠ[𝓝 z] fun x => a * Real.sinh (g x) * D v g x := by
    filter_upwards [h.near,eventually_eventually_nhds.mpr he] with x hu hx
    exact d_change hu hx v
  have ht := (((Real.hasDerivAt_sinh (g z)).const_mul a).comp_hasFDerivAt z h.diff.hasFDerivAt)
  have hd := DFunLike.congr_fun ((ht.mul (h.D v).diff.hasFDerivAt).congr_of_eventuallyEq hg).fderiv v
  change D v (D v f) z = a * Real.sinh (g z) * D v (D v g) z +
    D v g z * (a * Real.cosh (g z) * D v g z) at hd
  rw [hd,he.eq_of_nhds]
  ring

theorem lap_potential (h : Smooth f z) (ha : 0 < a) (hf : a < f z) {b N T : ℝ} (hb : 0 ≤ b)
    (hL : Weak.lap f z = N + T)
    (hN : f z * (D 1 f z ^ 2 + D Complex.I f z ^ 2) ≤ (f z ^ 2 - a^2) * N)
    (hT : T^2 ≤ (f z ^ 2 - a^2) * b^2) : -b ≤ Weak.lap (potential a f) z := by
  let g := potential a f
  have hg : Smooth g z := smooth_potential h ha hf
  have hp : 0 < g z := Real.arcosh_pos ((one_lt_div ha).mpr hf)
  let S := a * Real.sinh (g z)
  have hS : 0 < S := mul_pos ha (Real.sinh_pos_iff.mpr hp)
  have he : f =ᶠ[𝓝 z] fun x => a * Real.cosh (g x) := by
    filter_upwards [h.at.continuousAt.eventually (eventually_gt_nhds hf)] with x hx
    change f x = a * Real.cosh (Real.arcosh (f x / a))
    rw [Real.cosh_arcosh ((one_le_div ha).mpr hx.le),mul_div_cancel₀ _ ha.ne']
  have hc : f z ^ 2 - a^2 = S^2 := by
    rw [he.eq_of_nhds,mul_pow,show S = a * Real.sinh (g z) from rfl,mul_pow]
    linear_combination a^2 * Real.cosh_sq_sub_sinh_sq (g z)
  rw [hc,← mul_pow] at hT
  have ht : -(S * b) ≤ T := (abs_le.mp ((sq_le_sq₀ (abs_nonneg _) (mul_nonneg hS.le hb)).mp
    (by rwa [sq_abs]))).1
  have hv (v : ℂ) : D v f z = S * D v g z := d_change hg he v
  rw [hc,hv,hv,mul_pow S (D 1 g z),mul_pow S (D Complex.I g z),← mul_add,mul_left_comm] at hN
  have hu := le_of_mul_le_mul_left hN (sq_pos_of_pos hS)
  have hl : Weak.lap f z = S * Weak.lap g z + f z * (D 1 g z ^ 2 + D Complex.I g z ^ 2) := by
    change D 1 (D 1 f) z + D Complex.I (D Complex.I f) z =
      (a * Real.sinh (g z)) * (D 1 (D 1 g) z + D Complex.I (D Complex.I g) z) + _
    rw [dd_change hg he,dd_change hg he]
    ring
  change -b ≤ Weak.lap g z
  apply le_of_mul_le_mul_left _ hS
  linarith only [hl,hL,ht,hu]

end
end ZilberPink.Energy.Dirichlet.TraceDistance
