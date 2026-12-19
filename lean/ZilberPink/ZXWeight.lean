import ZilberPink.ZXOrder

/-!
# A rank-dependent tilt

The squared-coefficient estimate is monotone in the
squared score. One sufficiently small exponent works
simultaneously for all scores within a fixed bound.
-/

namespace ZilberPink.Coordinates.FixedPart.Layers

open Finset Filter
open scoped Topology

variable {r : ℕ} {w p : ℤ} {a : Fin r → ℤ} (J : Layers w a)

def balancedWeight (e : ℝ) (p : ℤ) : ℝ := if p ∈ J.indices then 1 + J.score p * (2 * e) else 0

def balancedCoeff (e : ℝ) (p : ℤ) : ℝ := J.balancedWeight e p + J.balancedWeight e (p - 1)

noncomputable def balancedPencil (e : ℝ) (he : 0 < e) : Pencil w a :=
  ⟨J.edges, J.balancedCoeff e, e, he, J.flip, fun i => ⟨J.cut (J.center i), J.cut_succ (J.center i)⟩⟩

theorem balanced_sum_coeff (e : ℝ) (f : ℤ → ℝ) :
    ∑ p ∈ J.edges, J.balancedCoeff e p * f p = ∑ j ∈ J.indices, J.balancedWeight e j * (f j + f (j + 1)) := by
  simp only [balancedCoeff, add_mul, mul_add, sum_add_distrib]
  congr 1
  · exact (sum_subset (fun _ hp => J.cut hp) fun p _ hp => by simp only [balancedWeight, if_neg hp, zero_mul]).symm
  · rw [J.sum_succ _ (by intro p hp; simp only [balancedWeight, if_neg hp, zero_mul])]
    simp only [add_sub_cancel_right]

theorem balanced_weight_flip (e : ℝ) (hp : p ∈ J.indices) : J.balancedWeight e p + J.balancedWeight e (w - p) = 2 := by
  simp only [balancedWeight, if_pos hp, if_pos (J.symm _ hp), score_flip]
  ring

theorem balanced_coeff_flip (e : ℝ) (hp : p ∈ J.indices) (hq : p - 1 ∈ J.indices) :
    J.balancedCoeff e p + J.balancedCoeff e (w + 1 - p) = 4 := by
  unfold balancedCoeff
  rw [show w + 1 - p - 1 = w - p by omega, show w + 1 - p = w - (p - 1) by omega]
  linarith only [J.balanced_weight_flip e hp, J.balanced_weight_flip e hq]

theorem balanced_coeff_succ (e : ℝ) (hp : p ∈ J.indices) (hq : p + 1 ∈ J.indices) :
    J.balancedCoeff e (p + 1) = 2 * (1 + (J.score p - 1) * (2 * e)) := by
  simp only [balancedCoeff, balancedWeight, if_pos hp, if_pos hq, add_sub_cancel_right, J.score_succ hp hq]
  ring


private theorem uniform_tilt (b : ℝ) : ∃ e : ℝ, 0 < e ∧ ∀ x : ℝ, |x| ≤ b →
    (1 + 2 * e) * ((2 * (1 + (x - 1) * (2 * e)))^2 + (2 * (1 + (-x - 1) * (2 * e)))^2) < 8 := by
  let f := fun e : ℝ => 2 - 4 * (b ^ 2 - 1) * e - 8 * (1 + b ^ 2) * e ^ 2
  have hc : Continuous f := by unfold f; fun_prop
  have hh := hc.continuousAt.eventually (eventually_gt_nhds (show 0 < f 0 by simp [f]))
  obtain ⟨e, he, hf⟩ := ((show ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < e from self_mem_nhdsWithin).and
    (hh.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨e,he,fun x hx => ?_⟩
  have hk := mul_pos he hf
  have hs : x^2 ≤ b^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) hx 2
  have hw := mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ e^2*(1+2*e) by positivity)
  dsimp only [f] at hk
  nlinarith only [hk,hw]

def Balanced (e : ℝ) : Prop :=
  ∀ i, (1 + 2 * e) * (J.balancedCoeff e (a i + 1)^2 + J.balancedCoeff e (w - a i + 1)^2) < 8

theorem uniform_balanced (r : ℕ) :
    ∃ e : ℝ, 0 < e ∧ ∀ w : ℤ, ∀ a : Fin r → ℤ, ∀ J : Layers w a, J.indices.card ≤ 6*r → J.Balanced e := by
  obtain ⟨e,he,h⟩ := uniform_tilt (6*r : ℕ)
  refine ⟨e,he,fun w a J hJ i => ?_⟩
  have hq : w - a i + 1 ∈ J.indices := by
    rw [show w - a i + 1 = w - (a i - 1) by omega]
    exact J.symm _ (J.lower i)
  rw [J.balanced_coeff_succ e (J.center i) (J.upper i),J.balanced_coeff_succ e (J.symm _ (J.center i)) hq,J.score_flip]
  exact h _ ((J.score_bound _).trans (Nat.cast_le.mpr hJ))

end ZilberPink.Coordinates.FixedPart.Layers
