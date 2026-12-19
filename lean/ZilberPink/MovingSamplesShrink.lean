import ZilberPink.MovingSamplesWindow
import ZilberPink.MovingSamplesRadius
import Mathlib.Analysis.Complex.Schwarz

/-!
# Uniform coordinate derivative on the inner part of a sampling sheet
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Filter Set MvPolynomial Precision Separation Sampling
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {L : Ultrafilter ℕ} {u : ℕ → ℕ} {Z : ℕ → Subvariety X} {j : Fin n}

variable {b : ℕ → X} {h κ g : ℝ} {d m e : ℕ}
    (W : M.SampleWindow L u κ j Z b) (G : ℕ → Vec W.dim → Vec m)

namespace SampleWindow

open Metric

theorem eventually_inner (hu : Tendsto u (L : Filter ℕ) atTop) (hκ : 0 < κ) (hg : κ < g) :
    ∀ᶠ a in (L : Filter ℕ), 2 * fineRadius u g a < fineRadius u κ a := by
  filter_upwards [fineRadius_le hu (hκ.trans hg) 1 2,sampleRadius_lt_fineRadius hu hκ hg] with a ha hb
  rw [neg_one_mul] at ha
  exact ha.trans_lt hb

def center (a : ℕ) := M.chart j (b a) ∘ W.π

theorem displacement :
    ∀ᶠ a in (L : Filter ℕ), ∀ t ∈ W.region a, dist (M.chart j (W.f a t)) (M.chart j (b a)) ≤
      2 * W.dim * dist t (W.center a) := by
  filter_upwards [W.spec] with a ha t ht
  let f := M.chart j ∘ W.f a
  let r := fineRadius u κ a
  have hr : 0 < r := Real.exp_pos _
  have hc : f (W.center a) = M.chart j (b a) := congrArg (M.chart j) ha.1
  have hd : DifferentiableOn ℂ f (ball (W.center a) r) := fun w hw =>
    (ha.2.1 _ hw).2.1.differentiableAt.differentiableWithinAt
  have hm : MapsTo f (ball (W.center a) r) (closedBall (f (W.center a)) (2*W.dim*r)) := by
    rw [hc]
    exact fun w hw => mem_closedBall.mpr (ha.2.1 _ hw).2.2.2
  have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball hd hm ht
  rw [hc,mul_div_cancel_right₀ _ hr.ne'] at h
  exact h

def shrink (hu : Tendsto u (L : Filter ℕ) atTop) (hκ : 0 < κ) (hg : κ < g) :
    M.SampleWindow L u g j Z b where
  dim := W.dim
  π := W.π
  f := W.f
  spec := by
    filter_upwards [W.spec,W.displacement,eventually_inner hu hκ hg] with a ha hf hh
    have hl : fineRadius u g a ≤ fineRadius u κ a := by
      linarith only [hh,show 0 < fineRadius u g a from Real.exp_pos _]
    refine ⟨ha.1,fun t ht => ?_,fun y hy hj hd => ha.2.2 _ hy hj (hd.trans_le hl)⟩
    have hv := ball_subset_ball hl ht
    have he := ha.2.1 _ hv
    exact ⟨he.1,he.2.1,he.2.2.1,(hf _ hv).trans (mul_le_mul_of_nonneg_left (mem_ball.mp ht).le (by positivity))⟩

theorem derivative :
    ∀ᶠ a in (L : Filter ℕ), ∀ t ∈ closedBall (W.center a) (fineRadius u κ a / 2),
      ‖fderiv ℂ (M.chart j ∘ W.f a) t‖ ≤ 8 * W.dim := by
  filter_upwards [W.spec] with a h t ht
  let f := M.chart j ∘ W.f a
  let R := fineRadius u κ a
  have hR : 0 < R := Real.exp_pos _
  have he : ball t (R / 2) ⊆ W.region a := by
    intro s hs
    apply mem_ball.mpr
    change dist s (W.center a) < R
    have ht' : dist t (W.center a) ≤ R / 2 := mem_closedBall.mp ht
    linarith only [mem_ball.mp hs,ht',dist_triangle s t (W.center a)]
  have hd : DifferentiableOn ℂ f (ball t (R / 2)) := fun s hs =>
    (h.2.1 _ (he hs)).2.1.differentiableAt.differentiableWithinAt
  have hm : MapsTo f (ball t (R/2)) (closedBall (f t) (4*W.dim*R)) := by
    intro s hs
    apply mem_closedBall.mpr
    have hr (v) (hv : v ∈ ball t (R / 2)) : dist (f v) (M.chart j (b a)) ≤ 2 * W.dim * R :=
      (h.2.1 _ (he hv)).2.2.2
    have hl := dist_triangle (f s) (M.chart j (b a)) (f t)
    rw [dist_comm (M.chart j (b a))] at hl
    linarith only [hl,hr s hs,hr t (mem_ball_self (half_pos hR))]
  refine (Complex.norm_fderiv_le_div_of_mapsTo_ball hd hm (half_pos hR)).trans_eq ?_
  apply (div_eq_iff (half_pos hR).ne').mpr
  ring

end SampleWindow
end
end ZilberPink.Coordinates.ProjectiveModel
