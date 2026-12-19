import ZilberPink.LegendrePermute
import Mathlib.Analysis.Convex.PathConnected

/-!
# The doubly cut plane is star-convex
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

theorem mem_cut {z : ℂ} : z ∈ cut ↔ (0 < z.re ∧ z.re < 1) ∨ z.im ≠ 0 := by
  by_cases h : z.im = 0
  · simp [cut,mem_domain,h,and_comm]
  exact iff_of_true (cut_nonreal h) (Or.inr h)

theorem cut_half : (1/2:ℂ) ∈ cut := mem_cut.mpr (Or.inl (by norm_num))

theorem cut_ne_one {z : ℂ} (h : z ∈ cut) : z ≠ 1 := by
  rintro rfl
  simp [mem_cut] at h

theorem cut_ne_zero {z : ℂ} (h : z ∈ cut) : z ≠ 0 := by
  rintro rfl
  simp [mem_cut] at h

theorem connected_cut : IsPreconnected cut := by
  suffices StarConvex ℝ (1/2:ℂ) cut from (this.isPathConnected cut_half).isConnected.isPreconnected
  intro z hz a b ha hb hab
  rcases hb.eq_or_lt with rfl | hb
  · rw [add_zero] at hab
    simpa [hab] using cut_half
  rw [mem_cut] at hz ⊢
  rcases hz with ⟨h₁,h₂⟩ | h
  · left
    have hc : (a • (1/2:ℂ) + b • z).re = a/2 + b*z.re := by
      rw [Complex.add_re,Complex.smul_re,Complex.smul_re,smul_eq_mul,smul_eq_mul]
      norm_num
      ring
    rw [hc]
    constructor
    · linarith only [ha,mul_pos hb h₁]
    · linarith only [ha,hab,mul_lt_mul_of_pos_left h₂ hb]
  right
  rw [Complex.add_im,Complex.smul_im,Complex.smul_im,show (1/2:ℂ).im = 0 by norm_num,smul_zero,zero_add,smul_eq_mul]
  exact mul_ne_zero hb.ne' h
end
end ZilberPink.Legendre
