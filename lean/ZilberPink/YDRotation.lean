import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Rotation separating all real projections

Sample finitely many slopes in a sector. Each pair of
points at distance at least h excludes at most one slope.
-/

namespace ZilberPink.Energy

open Set

noncomputable section

private theorem bad_slope_unique {N : ℕ} {z : ℂ} {h : ℝ} (hd : h ≤ ‖z‖)
    (k j : Fin N) (hk : |N*z.re - k.val*z.im| < h/8) (hj : |N*z.re - j.val*z.im| < h/8) :
    k = j := by
  by_contra hne
  have he : k.val ≠ j.val := fun he => hne (Fin.ext he)
  have hn : 1 ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by have := k.isLt; omega)
  have hdiff : 1 ≤ |(k.val : ℝ) - j.val| := by
    rcases lt_or_gt_of_ne he with h | h
    · have : (k.val : ℝ)+1 ≤ j.val := by exact_mod_cast (Nat.succ_le_iff.mpr h)
      linarith [neg_le_abs ((k.val:ℝ) - j.val)]
    · have : (j.val : ℝ)+1 ≤ k.val := by exact_mod_cast (Nat.succ_le_iff.mpr h)
      linarith [le_abs_self ((k.val:ℝ) - j.val)]
  have hi : |z.im| < h/4 := calc
    _ ≤ |(k.val : ℝ) - j.val| * |z.im| := le_mul_of_one_le_left (abs_nonneg _) hdiff
    _ = |(N*z.re - j.val*z.im) - (N*z.re - k.val*z.im)| := by rw [← abs_mul]; congr 1; ring
    _ < h/4 := by linarith [abs_sub (N*z.re - j.val*z.im) (N*z.re - k.val*z.im)]
  have hp : 0 < h := by linarith [abs_nonneg z.im]
  have hr : (N:ℝ)*|z.re| < (N:ℝ)*(h/2) := calc
    _ = |(N*z.re - k.val*z.im) + k.val*z.im| := by rw [sub_add_cancel,abs_mul,abs_of_nonneg (Nat.cast_nonneg N : (0:ℝ) ≤ N)]
    _ ≤ |N*z.re - k.val*z.im| + |k.val*z.im| := abs_add_le _ _
    _ ≤ |N*z.re - k.val*z.im| + N*|z.im| := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k.val : (0:ℝ) ≤ k.val)]
      exact add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr k.isLt.le) (abs_nonneg _)) _
    _ < _ := by nlinarith
  have hsmall : |z.re| < h/2 := (mul_lt_mul_iff_right₀ (by linarith : (0:ℝ) < N)).mp hr
  linarith [Complex.norm_le_abs_re_add_abs_im z]

private theorem exists_slope (F : Finset ℂ) (h : ℝ)
    (hd : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → h ≤ dist x y) (N : ℕ) (hn : F.card*F.card < N) :
    ∃ k : Fin N, ∀ x ∈ F, ∀ y ∈ F, x ≠ y → h/8 ≤ |N*(x-y).re - k.val*(x-y).im| := by
  classical
  by_contra he
  push Not at he
  choose x hx y hy hxy hlt using he
  let f : Fin N → ↥F × ↥F := fun i => (⟨x i,hx i⟩,⟨y i,hy i⟩)
  have hi : Function.Injective f := by
    intro i j hij
    have he : x i - y i = x j - y j := congrArg (fun p : ↥F × ↥F => p.1.val - p.2.val) hij
    apply bad_slope_unique (z := x i - y i) (h := h) _ i j (hlt i) (he.symm ▸ hlt j)
    simpa only [dist_eq_norm] using hd _ (hx i) _ (hy i) (hxy i)
  have hb := Fintype.card_le_of_injective f hi
  simp only [Fintype.card_fin,Fintype.card_prod,Fintype.card_coe] at hb
  exact hn.not_ge hb

theorem exists_separating_rotation (F : Finset ℂ) {h : ℝ} (hh : 0 < h)
    (hd : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → h ≤ dist x y) :
    ∃ α : ℂ, ‖α‖ = 1 ∧ ∀ x ∈ F, ∀ y ∈ F, x ≠ y →
      h / (16 * ((F.card : ℝ) + 1)^2) ≤ |(α*x).re - (α*y).re| := by
  let N := (F.card+1)^2
  obtain ⟨k,hk⟩ := exists_slope F h hd N (by dsimp [N]; nlinarith)
  let a : ℂ := ⟨N, k.val⟩
  have hn : 0 < (N:ℝ) := by dsimp [N]; positivity
  have ha : 0 < ‖a‖ := hn.trans_le ((le_abs_self _).trans (Complex.abs_re_le_norm a))
  have hb : ‖a‖ ≤ 2 * (N:ℝ) := by
    have hbound := Complex.norm_le_abs_re_add_abs_im a
    change ‖a‖ ≤ |(N:ℝ)| + |(k.val:ℝ)| at hbound
    rw [abs_of_pos hn,abs_of_nonneg (Nat.cast_nonneg _)] at hbound
    linarith [show (k.val:ℝ) ≤ N from Nat.cast_le.mpr k.isLt.le]
  let α : ℂ := ‖a‖⁻¹ • a
  have hu : ‖α‖ = 1 := by rw [show α = ‖a‖⁻¹ • a from rfl,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ha.le),inv_mul_cancel₀ ha.ne']
  refine ⟨α,hu,fun x hx y hy hxy => ?_⟩
  have he : (α*x).re - (α*y).re = ‖a‖⁻¹ * (N * (x-y).re - k.val * (x-y).im) := by
    rw [← Complex.sub_re,← mul_sub]
    dsimp only [α]
    rw [smul_mul_assoc,Complex.smul_re,smul_eq_mul,Complex.mul_re]
  rw [he,abs_mul,abs_of_nonneg (inv_nonneg.mpr ha.le),← div_eq_inv_mul]
  have hn' : ((F.card:ℝ)+1)^2 = N := by simp [N]
  rw [hn']
  calc
    _ = (h/8)/(2*(N:ℝ)) := by ring
    _ ≤ (h/8)/‖a‖ := div_le_div_of_nonneg_left (by positivity) ha hb
    _ ≤ _ := div_le_div_of_nonneg_right (hk x hx y hy hxy) ha.le

end
end ZilberPink.Energy
