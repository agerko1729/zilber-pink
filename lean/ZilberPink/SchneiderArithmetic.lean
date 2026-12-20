import ZilberPink.SchneiderFields
import ZilberPink.SchneiderTrajectory
import ZilberPink.RatioLogRoom

/-!
# Detecting exact elliptic Taylor zeros by the product formula
-/

namespace ZilberPink.Schneider

open Filter Set RatioLog
open scoped Topology
noncomputable section

open CauchyJet

def testCost (m L r H k : ℕ) := (m+(H+expense m L r))*k + (4*m*r+2*m*L)

namespace Seed

variable {K : Type} [Field K] {m L : ℕ} {D : Curve} {u : D.Center} {β : ℂ}
    {F : Seed K m} {σ : K →+* ℂ} (h : F.Matches σ D u.z β)

def factor (F : Seed K m) (D : Curve) (L r : ℕ) :=
  ((F.a:ℂ)*F.d*D.w)^r * ((F.a:ℂ)^(2*L)*(r.factorial:ℂ))

theorem factor_ne (F : Seed K m) (D : Curve) (L r : ℕ) : F.factor D L r ≠ 0 := by
  unfold factor
  have ha : (F.a:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr F.a_pos.ne'
  exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero (mul_ne_zero ha (Nat.cast_ne_zero.mpr F.d_pos.ne')) D.hw))
    (mul_ne_zero (pow_ne_zero _ ha) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))

theorem factor_bound (F : Seed K m) (D : Curve) (hw : ‖D.w‖ ≤ RatioLog.b m) (L : ℕ) {r : ℕ} (hr : r ≤ 2^m) :
    ‖F.factor D L r‖ ≤ RatioLog.b (4*m*r+2*m*L) := by
  have ha : (F.a:ℝ) ≤ RatioLog.b m := by unfold RatioLog.b; exact_mod_cast F.a_le
  have hd : (F.d:ℝ) ≤ RatioLog.b m := by unfold RatioLog.b; exact_mod_cast F.d_le
  have hb : (r.factorial:ℝ) ≤ RatioLog.b m ^ r := by
    unfold RatioLog.b
    exact_mod_cast (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left hr r)
  have hp := b_pos m
  calc
    _ = ((F.a:ℝ)*F.d*‖D.w‖)^r *((F.a:ℝ)^(2*L)*r.factorial) := by
      simp only [factor,norm_mul,norm_pow,Complex.norm_natCast]
    _ ≤ (RatioLog.b m * RatioLog.b m * RatioLog.b m)^r * (RatioLog.b m^(2*L) * RatioLog.b m^r) := by gcongr
    _ = _ := by
      simp only [← b_add,← b_mul]
      congr 1
      ring

include h

theorem Matches.realization (c : Grid L → ℤ) (r : ℕ) :
    σ (F.test c r) = F.factor D L r * coefficient (D.signal u.z c β) r := by
  have ha : (F.a:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr F.a_pos.ne'
  have hd : (F.d:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr F.d_pos.ne'
  have he := u.iterate F.a F.d β c ha hd r
  simp only [Curve.Center.trajectory,Curve.Center.Xf,Curve.Center.Yf,mul_zero,add_zero] at he
  rw [test,map_row,map_natCast,map_natCast,h.1,h.2.1,h.2.2.1,h.2.2.2,he,factor,coefficient,smul_eq_mul]
  have hr : (r.factorial:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  simp only [mul_assoc,mul_inv_cancel_left₀ hr]

theorem Matches.vanish {c : Grid L → ℤ} {r : ℕ} (he : F.test c r = 0) : coefficient (D.signal u.z c β) r = 0 := by
  have hh := h.realization c r
  rw [he,map_zero] at hh
  exact (mul_eq_zero.mp hh.symm).resolve_left (F.factor_ne D L r)

theorem Matches.zero_test [NumberField K] {k H A r : ℕ} {c : Grid L → ℤ}
    (hk : Module.finrank ℚ K ≤ k) (hw : ‖D.w‖ ≤ RatioLog.b m)
    (hL : L*L ≤ 2^m) (hN : 2*L+2*r+6 ≤ 2^m) (hc : ∀ i, |c i| ≤ 2^H)
    (ha : testCost m L r H k ≤ A) (he : RatioLog.b A*‖coefficient (D.signal u.z c β) r‖ < 1) :
    coefficient (D.signal u.z c β) r = 0 := by
  apply h.vanish
  apply (F.test_bound hc hL hN le_rfl).eq_zero σ
  rw [h.realization,norm_mul,← mul_assoc]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) he
  refine le_trans ?_ (b_mono ha)
  rw [testCost,b_add]
  exact mul_le_mul (b_mono (Nat.mul_le_mul_left _ hk)) (F.factor_bound D hw L (by omega))
    (norm_nonneg _) (b_pos _).le

end Seed
end
end ZilberPink.Schneider
