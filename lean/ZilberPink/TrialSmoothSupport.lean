import ZilberPink.TrialSmoothKernels

/-!
# Locality and linearity of averaging on a disk
-/

namespace ZilberPink.Energy.TrialSmooth

open Function Set Filter
open scoped Topology
noncomputable section

open Metric MeasureTheory
open scoped ContDiff


variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {n : ℕ} {x : ℂ} {f g : ℂ → E}

def weight (n : ℕ) := (φ n).normed volume

theorem inside {w : ℂ} (h : weight n w ≠ 0) : x-w ∈ ball x (radius n) := by
  change w ∈ Function.support ((φ n).normed volume) at h
  rw [(φ n).support_normed_eq,mem_ball,dist_zero_right] at h
  simpa [mem_ball,dist_eq_norm,φ] using h

theorem avg_congr (h : EqOn f g (ball x (radius n))) : avg f n x = avg g n x := by
  change (∫ w, weight n w • f (x-w)) = ∫ w, weight n w • g (x-w)
  apply integral_congr_ae
  refine .of_forall fun w => ?_
  by_cases hw : weight n w = 0
  · simp [hw]
  exact congrArg (fun a : E => weight n w • a) (h (inside hw))

theorem continuous_weighted (hf : ∀ y ∈ closedBall x (radius n), ContinuousAt f y) :
    Continuous (fun w => weight n w • f (x-w)) := by
  apply continuous_iff_continuousAt.mpr
  intro w
  let L := fun w : ℂ => x-w
  have hL : Continuous L := continuous_const.sub continuous_id
  by_cases h : L w ∈ closedBall x (radius n)
  · exact (φ n).continuous_normed.continuousAt.smul ((hf _ h).comp hL.continuousAt)
  apply (continuousAt_const (y := (0 : E))).congr_of_eventuallyEq
  filter_upwards [hL.continuousAt.eventually (isClosed_closedBall.isOpen_compl.mem_nhds h)] with u hu
  rw [not_ne_iff.mp (fun hn => hu (ball_subset_closedBall (inside hn))),zero_smul]


theorem integrable_weighted (hf : ∀ y ∈ closedBall x (radius n), ContinuousAt f y) :
    Integrable (fun w => weight n w • f (x-w)) := by
  apply (continuous_weighted hf).integrable_of_hasCompactSupport
  apply ((φ n).hasCompactSupport_normed (μ := volume)).of_isClosed_subset (isClosed_tsupport _)
  apply closure_mono
  exact fun _ h he => h (by simp [weight,he])

theorem map_avg [CompleteSpace E] [CompleteSpace E']
    (A : E →L[ℝ] E') (hf : ∀ y ∈ closedBall x (radius n), ContinuousAt f y) :
    avg (A ∘ f) n x = A (avg f n x) := by
  change (∫ w, weight n w • A (f (x-w))) = A (∫ w, weight n w • f (x-w))
  rw [← A.integral_comp_comm (integrable_weighted hf)]
  simp only [map_smul]

end
end ZilberPink.Energy.TrialSmooth
