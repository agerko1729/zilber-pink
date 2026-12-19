import ZilberPink.LegendreIntegral
import Mathlib.Tactic.FieldSimp

/-!
# The involutions permuting zero, one and infinity
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

def cut : Set ℂ := {z | z ∈ domain ∧ 1-z ∈ domain}

theorem open_cut : IsOpen cut := open_domain.inter (open_domain.preimage (continuous_const.sub continuous_id))

def S (z : ℂ) : ℂ := 1-z
def T (z : ℂ) : ℂ := z/(z-1)

theorem S_S (z : ℂ) : S (S z) = z := sub_sub_cancel _ _
theorem T_T {z : ℂ} (h : z ≠ 1) : T (T z) = z := by
  have hh : T z - 1 = (z-1)⁻¹ := by unfold T; field_simp [sub_ne_zero.mpr h]; ring
  change T z / (T z - 1) = z
  rw [hh,T,div_inv_eq_mul,div_mul_cancel₀ _ (sub_ne_zero.mpr h)]

theorem S_im (z : ℂ) : (S z).im = -z.im := by simp [S]
theorem T_im (z : ℂ) : (T z).im = -z.im / Complex.normSq (z-1) := by
  simp only [T,Complex.div_im,Complex.sub_re,Complex.one_re,Complex.sub_im,Complex.one_im,sub_zero]
  ring

theorem cut_nonreal {z : ℂ} (h : z.im ≠ 0) : z ∈ cut :=
  ⟨mem_domain.mpr (.inr h),mem_domain.mpr (.inr (by simpa using h))⟩

theorem nonreal_ne_one {z : ℂ} (h : z.im ≠ 0) : z ≠ 1 := fun he => h (congrArg Complex.im he)
theorem nonreal_ne_zero {z : ℂ} (h : z.im ≠ 0) : z ≠ 0 := fun he => h (congrArg Complex.im he)

theorem T_im_ne {z : ℂ} (h : z.im ≠ 0) : (T z).im ≠ 0 := by
  rw [T_im]
  exact div_ne_zero (neg_ne_zero.mpr h) (Complex.normSq_pos.mpr (sub_ne_zero.mpr (nonreal_ne_one h))).ne'
end
end ZilberPink.Legendre
