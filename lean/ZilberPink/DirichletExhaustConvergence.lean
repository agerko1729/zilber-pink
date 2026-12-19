import ZilberPink.DirichletCutoffs

/-!
# Convergence with a vanishing error in the integral bound
-/

namespace ZilberPink.Energy.Dirichlet

open Function Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section

theorem CutoffSequence.integrable {U : Set ℂ} (C : CutoffSequence U) (n : ℕ) :
    Integrable (fun x => ‖fderiv ℝ (C.ψ n) x‖^2) := by
  apply (((C.smooth n).continuous_fderiv (by simp)).norm.pow 2).integrable_of_hasCompactSupport
  refine (C.compact n).of_isClosed_subset (isClosed_tsupport _) (closure_minimal ?_ (isClosed_tsupport _))
  intro x hx
  by_contra! hh
  apply hx
  dsimp only
  rw [fderiv_of_notMem_tsupport ℝ hh,norm_zero,zero_pow two_ne_zero]

theorem integral_converges {U : Set ℂ} (ho : MeasurableSet U) {f c : ℂ → ℝ}
    {a b : ℕ → ℂ → ℝ} (ha : ∀ n, ContinuousOn (a n) U) (hc : ContinuousOn c U)
    (hi : IntegrableOn c U) (hj : ∀ n, IntegrableOn (b n) U)
    (hn : ∀ n x, 0 ≤ a n x) (hp : ∀ n x, 0 ≤ b n x) (hpos : ∀ x, 0 ≤ c x)
    (hr : ∀ n x, x ∈ U → a n x ≤ c x + b n x) (hs : ∀ x ∈ U, f x ≤ c x)
    (hv : ∀ x ∈ U, Tendsto (fun n => a n x) atTop (𝓝 (f x)))
    (hz : Tendsto (fun n => ∫ x in U, b n x) atTop (𝓝 0)) :
    (∀ n, IntegrableOn (a n) U) ∧ Tendsto (fun n => ∫ x in U, a n x) atTop (𝓝 (∫ x in U, f x)) := by
  have hm (n : ℕ) : IntegrableOn (a n) U := by
    refine (hi.add (hj n)).mono' ((ha n).aestronglyMeasurable ho) ?_
    filter_upwards [ae_restrict_mem ho] with x hx
    rw [Real.norm_of_nonneg (hn n x)]
    exact hr n x hx
  let d (n : ℕ) (x : ℂ) := min (a n x) (c x)
  have hd (n : ℕ) : ContinuousOn (d n) U := fun x hx => (ha n x hx).min (hc x hx)
  have hb (n : ℕ) (x : ℂ) : ‖d n x‖ ≤ c x := by
    rw [Real.norm_of_nonneg (show 0 ≤ d n x from le_min (hn n x) (hpos x))]
    exact min_le_right _ _
  have hd' (n : ℕ) : IntegrableOn (d n) U :=
    hi.mono' ((hd n).aestronglyMeasurable ho) (.of_forall (hb n))
  have ht : Tendsto (fun n => ∫ x in U, d n x) atTop (𝓝 (∫ x in U, f x)) := by
    refine tendsto_integral_of_dominated_convergence c (fun n => (hd' n).1) hi
      (fun n => .of_forall (hb n)) ?_
    filter_upwards [ae_restrict_mem ho] with x hx
    rw [← min_eq_left (hs x hx)]
    exact (hv x hx).min tendsto_const_nhds
  have hsum := ht.add hz
  rw [add_zero] at hsum
  refine ⟨hm,tendsto_of_tendsto_of_tendsto_of_le_of_le' ht hsum (.of_forall fun n => ?_)
    (.of_forall fun n => ?_)⟩
  · exact integral_mono (hd' n) (hm n) fun x => min_le_left _ _
  · change (∫ x in U, a n x) ≤ (∫ x in U, d n x) + (∫ x in U, b n x)
    rw [← integral_add (hd' n) (hj n)]
    refine integral_mono_ae (hm n) ((hd' n).add (hj n)) ?_
    filter_upwards [ae_restrict_mem ho] with x hx
    change a n x ≤ min (a n x) (c x) + b n x
    rcases le_total (a n x) (c x) with hh|hh
    · rw [min_eq_left hh]
      exact le_add_of_nonneg_right (hp n x)
    · rw [min_eq_right hh]
      exact hr n x hx

end
end ZilberPink.Energy.Dirichlet
