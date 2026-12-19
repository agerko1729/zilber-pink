import ZilberPink.NFEdges

/-!
# Tilting the layer weights

Pairing each layer with its conjugate leaves the total mass
unchanged. At the next cut the sum of the squared coefficients
has a strictly negative first variation.
-/

namespace ZilberPink.Coordinates.FixedPart.Layers

open Filter
open scoped Topology

variable {r : ℕ} {w p : ℤ} {a : Fin r → ℤ} (J : Layers w a)

theorem weight_flip (e : ℝ) (hp : p ∈ J.indices) : J.weight e p + J.weight e (w - p) = 2 := by
  simp only [weight, if_pos hp, if_pos (J.symm _ hp), Int.cast_sub]
  ring

theorem coeff_flip (e : ℝ) (hp : p ∈ J.indices) (hq : p - 1 ∈ J.indices) :
    J.coeff e p + J.coeff e (w + 1 - p) = 4 := by
  unfold coeff
  rw [show w + 1 - p - 1 = w - p by omega, show w + 1 - p = w - (p - 1) by omega]
  linarith only [J.weight_flip e hp, J.weight_flip e hq]

theorem coeff_succ (e : ℝ) (hp : p ∈ J.indices) (hq : p + 1 ∈ J.indices) :
    J.coeff e (p + 1) = 2 * (1 + ((w : ℝ) - 2 * (p : ℝ) - 1) * (2 * e)) := by
  simp only [coeff, weight, if_pos hp, if_pos hq, add_sub_cancel_right, Int.cast_add, Int.cast_one]
  ring

private theorem strict_tilt (x : ℝ) : ∀ᶠ e in 𝓝[>] (0 : ℝ),
    (1 + 2 * e) * ((2 * (1 + (x - 1) * (2 * e)))^2 + (2 * (1 + (-x - 1) * (2 * e)))^2) < 8 := by
  let f := fun e : ℝ => 2 - 4 * (x ^ 2 - 1) * e - 8 * (1 + x ^ 2) * e ^ 2
  have hc : Continuous f := by unfold f; fun_prop
  have hh := hc.continuousAt.eventually (eventually_gt_nhds (show 0 < f 0 by simp [f]))
  filter_upwards [hh.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with e he hp
  have hk := mul_pos (show 0 < e from hp) he
  dsimp only [f] at hk
  nlinarith only [hk]

def Tilt (e : ℝ) : Prop :=
  ∀ i, (1 + 2 * e) * (J.coeff e (a i + 1)^2 + J.coeff e (w - a i + 1)^2) < 8

theorem exists_tilt : ∃ e, 0 < e ∧ J.Tilt e := by
  have h : ∀ᶠ e in 𝓝[>] (0 : ℝ), J.Tilt e := by
    apply eventually_all.mpr
    intro i
    have hq : w - a i + 1 ∈ J.indices := by
      rw [show w - a i + 1 = w - (a i - 1) by omega]
      exact J.symm _ (J.lower i)
    filter_upwards [strict_tilt ((w : ℝ) - 2 * (a i : ℝ))] with e he
    rw [J.coeff_succ e (J.center i) (J.upper i), J.coeff_succ e (J.symm _ (J.center i)) hq,
      Int.cast_sub, show (w : ℝ) - 2 * ((w : ℝ) - (a i : ℝ)) = -((w : ℝ) - 2 * (a i : ℝ)) by ring]
    exact he
  exact ((show ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < e from self_mem_nhdsWithin).and h).exists

end ZilberPink.Coordinates.FixedPart.Layers
