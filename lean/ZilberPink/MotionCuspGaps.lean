import ZilberPink.MotionCuspScale

/-!
# Speeds from puncture-free annuli

The log-radius of another puncture bounds the width
of an annulus. For the center puncture itself, the
convention that the real logarithm of zero is zero
introduces an extra constraint at radius one.
-/

namespace ZilberPink.Energy.Cutoff.CuspScale

open Set Metric

noncomputable section

variable {P : Finset ℂ} (B : CuspScale P)

def annulusGap (p q x : ℂ) := dist x p * |Real.log (dist x p) - Real.log (dist q p)|

theorem continuous_annulusGap (p q : ℂ) : Continuous (annulusGap p q) := by
  have he (x : ℂ) : annulusGap p q x =
      |dist x p * Real.log (dist x p) - dist x p * Real.log (dist q p)| := by
    rw [← mul_sub,abs_mul,abs_of_nonneg dist_nonneg,annulusGap]
  have h : Continuous (fun x : ℂ => dist x p) := continuous_id.dist continuous_const
  rw [show annulusGap p q = _ from funext he]
  exact ((Real.continuous_mul_log.comp h).sub (h.mul continuous_const)).abs

def annulusSpeed (p x : ℂ) := P.inf' B.nonempty (fun q => annulusGap p q x)

def uniformSpeed (x : ℂ) := max (B.speed x) (P.sup' B.nonempty (fun p => B.annulusSpeed p x))

def uniformDensity (x : ℂ) := (B.uniformSpeed x)⁻¹

theorem annulusSpeed_le {q : ℂ} (hq : q ∈ P) (p x : ℂ) :
    B.annulusSpeed p x ≤ annulusGap p q x := Finset.inf'_le _ hq

theorem speed_le_uniformSpeed (x : ℂ) : B.speed x ≤ B.uniformSpeed x := le_max_left _ _

theorem annulusSpeed_le_uniformSpeed {p : ℂ} (hp : p ∈ P) (x : ℂ) :
    B.annulusSpeed p x ≤ B.uniformSpeed x :=
  (Finset.le_sup' (fun t => B.annulusSpeed t x) hp).trans (le_max_right _ _)

theorem continuous_uniformSpeed : Continuous B.uniformSpeed :=
  B.continuous_speed.max (Continuous.finset_sup'_apply B.nonempty fun p _ =>
    Continuous.finset_inf'_apply B.nonempty fun q _ => continuous_annulusGap p q)

theorem uniformSpeed_pos {x : ℂ} (hx : x ∉ P) : 0 < B.uniformSpeed x :=
  (B.speed_pos hx).trans_le (B.speed_le_uniformSpeed x)

theorem measurable_uniformDensity : Measurable B.uniformDensity := B.continuous_uniformSpeed.measurable.inv

theorem continuousOn_uniformDensity : ContinuousOn B.uniformDensity (P : Set ℂ)ᶜ :=
  B.continuous_uniformSpeed.continuousOn.inv₀ (fun _ hx => (B.uniformSpeed_pos hx).ne')

theorem uniformDensity_pos {x : ℂ} (hx : x ∉ P) : 0 < B.uniformDensity x :=
  inv_pos.mpr (B.uniformSpeed_pos hx)

theorem uniformDensity_nonneg (x : ℂ) : 0 ≤ B.uniformDensity x :=
  inv_nonneg.mpr (infDist_nonneg.trans ((B.distance_le x).trans (B.speed_le_uniformSpeed x)))

theorem uniformDensity_zero {x : ℂ} (hx : x ∈ P) : B.uniformDensity x = 0 := by
  have he : B.speed x = 0 := inv_eq_zero.mp (B.density_zero hx)
  have hh : P.sup' B.nonempty (fun p => B.annulusSpeed p x) ≤ 0 := by
    refine Finset.sup'_le _ _ fun p _ => ?_
    exact (B.annulusSpeed_le hx p x).trans_eq (by simp [annulusGap])
  rw [uniformDensity,uniformSpeed,he,max_eq_left hh,inv_zero]

theorem uniformDensity_le (x : ℂ) : B.uniformDensity x ≤ B.density x := by
  by_cases hx : x ∈ P
  · rw [B.uniformDensity_zero hx,B.density_zero hx]
  exact (inv_le_inv₀ (B.uniformSpeed_pos hx) (B.speed_pos hx)).mpr (B.speed_le_uniformSpeed x)

end
end ZilberPink.Energy.Cutoff.CuspScale
