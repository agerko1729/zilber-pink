import ZilberPink.PointMotionBoundary

/-!
# Distance to low pole and branch equations on the ambient chart

A test meeting the original member properly has no zeros
anywhere in a negligible ball about the chosen sample.
This conclusion does not apply to an equation vanishing
identically on that member.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Filter Set MvPolynomial Precision Separation Sampling
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {L : Ultrafilter ℕ} {u : ℕ → ℕ} {Z : ℕ → Subvariety X} {j : Fin n}


variable {h : ℝ} {b : ℕ → X} {r : ℕ → ℝ}
    (hb : M.BaseSamples L u h j Z b) (hu : 0 ≤ h ∧ Tendsto u (L : Filter ℕ) atTop)
    (hm : ∀ i, Moderate L u h (fun a => M.chart j (b a) i))

include hb hu hm in
theorem BaseSamples.negligible_ball_bounds {q : ℕ → JetRing n} (hq : LowHeight L u q)
    (hr : NegligibleNorm L u h r) {s : ℝ} (hs : h < s) :
    ∀ᶠ a in (L : Filter ℕ), ∀ w ∈ Metric.ball (M.chart j (b a)) (r a),
      ‖eval w (q a)‖ ≤ Real.exp ((u a:ℝ)^s) ∧
        (q a ∉ M.chartIdeal j (Z a : Set X) → Real.exp (-((u a:ℝ)^s)) < ‖eval w (q a)‖) := by
  apply eventually_ball_of_negligible hr
  intro w hw
  have he : ∀ i, Negligible L u h (fun a => M.chart j (b a) i - w a i) := (negligibleNorm_vec hu).mp hw
  have hw' (i) : Moderate L u h (fun a => w a i) := by
    simpa only [sub_sub_cancel] using (hm i).sub hu (he i).moderate
  have he' := (hq.eval hu hm he).2
  have ht := hq.moderate_eval hu hw' s hs
  by_cases hn : ∀ᶠ a in (L : Filter ℕ), ‖eval (w a) (q a)‖ ≤ Real.exp (-((u a:ℝ)^s))
  · have hv : Negligible L u h (fun a => eval (M.chart j (b a)) (q a)) := by
      simpa only [sub_add_cancel] using he'.add hu (show Negligible L u h (fun a => eval (w a) (q a)) from ⟨s,hs,hn⟩)
    exact (ht.and (hb.test q hq hv)).mono fun _ ha => ⟨ha.1,fun h => (h ((M.mem_chartIdeal _ _ _).mpr ha.2)).elim⟩
  exact (ht.and (Ultrafilter.eventually_not.mpr hn)).mono fun _ ha => ⟨ha.1,fun _ => lt_of_not_ge ha.2⟩

include hb hu hm in
theorem BaseSamples.low_poles {F : ℕ → Finset (JetRing n)} (hF : LowHeightList L u F)
    (hr : NegligibleNorm L u h r) {s : ℝ} (hs : h < s) :
    ∀ᶠ a in (L : Filter ℕ), ∀ q ∈ F a, ∀ w ∈ Metric.ball (M.chart j (b a)) (r a),
      ‖eval w q‖ ≤ Real.exp ((u a:ℝ)^s) ∧
        (q ∉ M.chartIdeal j (Z a : Set X) → Real.exp (-((u a:ℝ)^s)) < ‖eval w q‖) := by
  apply hF.eventually_all
  exact fun q hq _ => hb.negligible_ball_bounds hu hm hq hr hs


end
end ZilberPink.Coordinates.ProjectiveModel
