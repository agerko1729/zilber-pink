import ZilberPink.MovingSamplesWindow

/-!
# Quantitative avoidance of poles on the entire sheet

The lower bound applies to a test only if that test does
not vanish identically on the sampled member.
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

theorem low_poles (hb : M.BaseSamples L u h j Z b) (hu : 0 ≤ h ∧ Tendsto u (L : Filter ℕ) atTop)
    (hm : ∀ i, Moderate L u h (fun a => M.chart j (b a) i))
    (hk : h < κ) {F : ℕ → Finset (JetRing n)} (hF : LowHeightList L u F) {s : ℝ} (hs : h < s) :
    ∀ᶠ a in (L : Filter ℕ), ∀ q ∈ F a, ∀ t ∈ W.region a,
      ‖eval (M.chart j (W.f a t)) q‖ ≤ Real.exp ((u a:ℝ)^s) ∧
        (q ∉ M.chartIdeal j (Z a : Set X) → Real.exp (-((u a:ℝ)^s)) < ‖eval (M.chart j (W.f a t)) q‖) := by
  have hr := negligible_fineRadius hu hk (2*W.dim+1)
  filter_upwards [hb.low_poles hu hm hF hr hs,W.spec] with a h hw q hq t ht
  apply h q hq _ (Metric.mem_ball.mpr ?_)
  have hv := (hw.2.1 _ ht).2.2.2
  exact hv.trans_lt (mul_lt_mul_of_pos_right (lt_add_one _) (Real.exp_pos _))

theorem ratio_bound (hb : M.BaseSamples L u h j Z b) (hu : 0 ≤ h ∧ Tendsto u (L : Filter ℕ) atTop)
    (hm : ∀ i, Moderate L u h (fun a => M.chart j (b a) i))
    (hk : h < κ) {F : ℕ → Finset (JetRing n)} (hF : LowHeightList L u F) {s : ℝ} (hs : h < s) :
    ∀ᶠ a in (L : Filter ℕ), ∀ q ∈ F a, ∀ p ∈ F a, p ∉ M.chartIdeal j (Z a : Set X) → ∀ t ∈ W.region a,
      let v := M.chart j (W.f a t)
      eval v p ≠ 0 ∧ ‖eval v q / eval v p‖ ≤ Real.exp (2 * (u a:ℝ)^s) := by
  filter_upwards [W.low_poles hb hu hm hk hF hs] with a h q hq p hp hn t ht
  have hl := (h _ hp _ ht).2 hn
  refine ⟨norm_pos_iff.mp ((Real.exp_pos _).trans hl),?_⟩
  rw [norm_div,two_mul,Real.exp_add]
  have hh := div_le_div₀ (Real.exp_pos _).le (h _ hq _ ht).1 (Real.exp_pos _) hl.le
  simpa only [Real.exp_neg,div_inv_eq_mul] using hh

end SampleWindow
end
end ZilberPink.Coordinates.ProjectiveModel
