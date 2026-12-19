import ZilberPink.YGDepth
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# A disk speed and its reciprocal on the punctured plane

Use the largest of the distance to the punctures and
the two logarithmic speeds near the finite punctures
and infinity. The reciprocal is set to zero at punctures.
-/

namespace ZilberPink.Energy.Cutoff

open Set Metric

structure CuspScale (P : Finset ℂ) where
  ε : ℝ
  R : ℝ
  nonempty : P.Nonempty
  ε_pos : 0 < ε
  le_radius : ε ≤ R
  sep : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → 3*ε ≤ dist p q
  bound : ∀ p ∈ P, ‖p‖ ≤ R/2

namespace CuspScale

noncomputable section

variable {P : Finset ℂ} (B : CuspScale P)

theorem R_pos : 0 < B.R := B.ε_pos.trans_le B.le_radius

def speed (x : ℂ) : ℝ :=
  let d := infDist x (P : Set ℂ)
  max d (max (2 * d * Real.log (B.ε / d)) (2 * ‖x‖ * Real.log (‖x‖ / B.R)))

def density (x : ℂ) : ℝ := (B.speed x)⁻¹

theorem distance_le (x : ℂ) : infDist x (P : Set ℂ) ≤ B.speed x := le_max_left _ _

theorem inner_le (x : ℂ) : 2 * infDist x (P : Set ℂ) * Real.log (B.ε / infDist x (P : Set ℂ)) ≤ B.speed x :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem outer_le (x : ℂ) : 2 * ‖x‖ * Real.log (‖x‖ / B.R) ≤ B.speed x :=
  (le_max_right _ _).trans (le_max_right _ _)

include B in
theorem distance_pos {x : ℂ} (hx : x ∉ P) : 0 < infDist x (P : Set ℂ) :=
  (P.finite_toSet.isClosed.notMem_iff_infDist_pos B.nonempty).mp hx

theorem speed_pos {x : ℂ} (hx : x ∉ P) : 0 < B.speed x :=
  (B.distance_pos hx).trans_le (B.distance_le x)

theorem density_pos {x : ℂ} (hx : x ∉ P) : 0 < B.density x := inv_pos.mpr (B.speed_pos hx)

theorem density_nonneg (x : ℂ) : 0 ≤ B.density x :=
  inv_nonneg.mpr (infDist_nonneg.trans (B.distance_le x))

theorem density_zero {p : ℂ} (hp : p ∈ P) : B.density p = 0 := by
  have hr : ‖p‖ ≤ B.R := by linarith [B.bound p hp,B.R_pos]
  have hl := Real.log_nonpos (div_nonneg (norm_nonneg p) B.R_pos.le) ((div_le_one B.R_pos).mpr hr)
  have ho : 2 * ‖p‖ * Real.log (‖p‖ / B.R) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hl
  have he : infDist p (P : Set ℂ) = 0 := infDist_zero_of_mem hp
  simp [density,speed,he,ho]

theorem continuous_speed : Continuous B.speed := by
  have hi : Continuous (fun d : ℝ => 2*d * Real.log (B.ε/d)) := by
    have he (d : ℝ) : 2*d * Real.log (B.ε/d) = 2 * (d * Real.log B.ε - d * Real.log d) := by
      by_cases h : d = 0
      · simp [h]
      rw [Real.log_div B.ε_pos.ne' h]
      ring
    simp_rw [he]
    exact continuous_const.mul ((continuous_id.mul continuous_const).sub Real.continuous_mul_log)
  have ho : Continuous (fun d : ℝ => 2*d * Real.log (d/B.R)) := by
    have he (d : ℝ) : 2*d * Real.log (d/B.R) = 2 * (d * Real.log d - d * Real.log B.R) := by
      by_cases h : d = 0
      · simp [h]
      rw [Real.log_div h B.R_pos.ne']
      ring
    simp_rw [he]
    exact continuous_const.mul (Real.continuous_mul_log.sub (continuous_id.mul continuous_const))
  have hd := continuous_infDist_pt (P : Set ℂ)
  exact hd.max ((hi.comp hd).max (ho.comp continuous_norm))

theorem measurable_density : Measurable B.density := B.continuous_speed.measurable.inv

theorem continuousOn_density : ContinuousOn B.density (P : Set ℂ)ᶜ :=
  B.continuous_speed.continuousOn.inv₀ (fun _ hx => (B.speed_pos hx).ne')

theorem nearest {p x : ℂ} (hp : p ∈ P) (hx : dist x p < B.ε) :
    infDist x (P : Set ℂ) = dist x p := by
  obtain ⟨q,hq,he⟩ := P.finite_toSet.isCompact.exists_infDist_eq_dist B.nonempty x
  by_cases h : p = q
  · rwa [h]
  have hd : infDist x (P : Set ℂ) ≤ dist x p := infDist_le_dist_of_mem hp
  have ht := dist_triangle p x q
  rw [dist_comm p x] at ht
  linarith [B.sep p hp q hq h,B.ε_pos]

theorem inner_bound {p x : ℂ} (hp : p ∈ P) (h₀ : 0 < dist x p) (hx : dist x p < B.ε) :
    B.density x ≤ 1/(Real.log (B.ε/dist x p)*dist x p) := by
  have hl := Real.log_pos ((one_lt_div h₀).mpr hx)
  have hs := B.inner_le x
  rw [B.nearest hp hx] at hs
  rw [density,← one_div]
  apply one_div_le_one_div_of_le (mul_pos hl h₀)
  linarith [mul_pos hl h₀]

theorem outer_bound {x : ℂ} (hx : B.R < ‖x‖) :
    B.density x ≤ 1/(Real.log (‖x‖/B.R)*‖x‖) := by
  have hl := Real.log_pos ((one_lt_div B.R_pos).mpr hx)
  have h₀ := B.R_pos.trans hx
  rw [density,← one_div]
  apply one_div_le_one_div_of_le (mul_pos hl h₀)
  linarith [B.outer_le x,mul_pos hl h₀]

end
end CuspScale
end ZilberPink.Energy.Cutoff
