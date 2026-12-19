import ZilberPink.ACIInner
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Harmonic approximation of a paired subharmonic function

An upper and a lower comparison on the disk give a uniform error
of the order of the gap in the paired sum. The harmonic approximant
is the real part of an entire function.
-/

namespace ZilberPink.Coordinates.DiskMetric

open PuncturedLine Set Metric Filter
open scoped Topology

theorem paired_approx {R ε : ℝ} (hr : 0 < R) (he : 0 < ε) {u v : ℂ → ℝ}
    (hu : ∀ z, ‖z‖ ≤ R → ContinuousAt u z ∧ MaximumGerm u z)
    (hv : ∀ z, ‖z‖ ≤ R → ContinuousAt v z ∧ MaximumGerm v z)
    (hh : ∀ z, ‖z‖ ≤ R → 2 ≤ u z + v z ∧ u z + v z ≤ 2 + 2*ε) :
    ∃ b : ℂ → ℂ, (∀ z, AnalyticAt ℂ b z) ∧ ∀ z, ‖z‖ ≤ R →
      -ε/4 ≤ (b z).re - u z ∧ (b z).re - u z ≤ 9/4*ε := by
  have hc : ContinuousOn u (sphere 0 R) := by
    intro x hx
    exact (hu x (le_of_eq (by simpa using hx))).1.continuousWithinAt
  obtain ⟨b,hb,h⟩ := exists_harmonic_approx hc (show 0 < ε/4 by positivity)
  have ht (x) : ContinuousAt (fun y => (b y).re) x := Complex.continuous_re.continuousAt.comp (hb x).continuousAt
  refine ⟨b,hb,fun z hz => ?_⟩
  have h₁ : u z - (b z).re ≤ ε/4 := by
    refine le_on_disk (u := fun t => u t - (b t).re) hr
      (fun x hx => ⟨(hu x hx).1.sub (ht x),(hu x hx).2.add_re (hb x).neg⟩) ?_ hz
    intro x hx
    linarith only [(abs_lt.mp (h x hx)).1]
  have h₂ : v z + (b z).re ≤ 2 + 9/4*ε := by
    refine le_on_disk (u := fun t => v t + (b t).re) hr
      (fun x hx => ⟨(hv x hx).1.add (ht x),(hv x hx).2.add_re (hb x)⟩) ?_ hz
    intro x hx
    linarith only [(hh x hx.le).2,(abs_lt.mp (h x hx)).2]
  constructor <;> linarith only [h₁,h₂,(hh z hz).1]

theorem harmonic_upper {R B : ℝ} (hr : 0 < R) (hp : 0 < B) {b : ℂ → ℂ}
    (hb : ∀ z, AnalyticAt ℂ b z) (hm : ∀ z, ‖z‖ ≤ R → (b z).re - (b 0).re ≤ B)
    {z : ℂ} (hz : ‖z‖ ≤ R) : (b z).re - (b 0).re ≤ 4*B*(‖z‖/R) := by
  rcases hz.eq_or_lt with he | hz
  · rw [he,div_self hr.ne',mul_one]
    exact (hm _ he.le).trans (by linarith only [hp])
  let g := fun t => Complex.exp ((b t - b 0) / (B : ℂ))
  have hg : Differentiable ℂ g := fun t => (((hb t).differentiableAt.sub_const _).div_const _).cexp
  have he (t) : ‖g t‖ = Real.exp (((b t).re - (b 0).re) / B) := by
    simp [g,Complex.norm_exp]
  have h₀ : g 0 = 1 := by simp [g]
  have hmap : MapsTo g (ball 0 R) (closedBall (g 0) 4) := by
    intro t ht
    have hh : ‖g t‖ ≤ Real.exp 1 := by
      rw [he,Real.exp_le_exp,div_le_one hp]
      exact hm _ (le_of_lt (by simpa using ht))
    rw [mem_closedBall,dist_eq_norm,h₀]
    have hb' := norm_sub_le (g t) (1:ℂ)
    rw [norm_one] at hb'
    linarith only [hb',hh,Real.exp_one_lt_three]
  have hl := Complex.dist_le_div_mul_dist_of_mapsTo_ball hg.differentiableOn hmap
    (show z ∈ ball 0 R by simpa using hz)
  rw [dist_eq_norm,dist_zero_right,h₀] at hl
  have hx := norm_sub_norm_le (g z) (1:ℂ)
  rw [he,norm_one] at hx
  have hs : ((b z).re - (b 0).re) / B ≤ 4/R*‖z‖ := by
    linarith only [hl,hx,Real.add_one_le_exp (((b z).re - (b 0).re) / B)]
  exact ((div_le_iff₀ hp).mp hs).trans_eq (by ring)

end ZilberPink.Coordinates.DiskMetric
