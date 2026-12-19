import ZilberPink.RelativeLawClip

/-!
# Bounded second moments give a square-integrable weak limit
-/

namespace ZilberPink.Transport.Law

open Function Set Filter
open scoped Topology
noncomputable section

open MeasureTheory

variable {I : Type*} {l : Filter I} [l.NeBot] {P : I → Law} {ν : ProbabilityMeasure ℝ}

theorem sq_of_weak {C : ℝ} (hC : ∀ᶠ i in l, (P i).second ≤ C)
    (ht : Tendsto (fun i => (P i).pm) l (𝓝 ν)) : Integrable (fun x : ℝ => x^2) (ν:Measure ℝ) := by
  have hf : Continuous (fun x : ℝ => x^2) := by fun_prop
  let q (n : ℕ) (x : ℝ) := min (x^2) n
  have hi (μ : ProbabilityMeasure ℝ) (n : ℕ) : Integrable (q n) (μ:Measure ℝ) :=
    clip_int hf sq_nonneg μ (Nat.cast_nonneg _)
  have hl (n : ℕ) : (∫ x, q n x ∂(ν:Measure ℝ)) ≤ C := by
    apply le_of_tendsto (clip_limit hf sq_nonneg ht (Nat.cast_nonneg n))
    filter_upwards [hC] with i hc
    exact (integral_mono (hi (P i).pm n) (P i).sq_integrable (fun x => min_le_left _ _)).trans hc
  let f (n : ℕ) (x : ℝ) := ENNReal.ofReal (q n x)
  have he (x : ℝ) : ENNReal.ofReal (x^2) = ⨆ n, f n x := by
    refine le_antisymm ?_ (iSup_le fun n => ENNReal.ofReal_le_ofReal (min_le_left _ _))
    obtain ⟨n,hn⟩ := exists_nat_gt (x^2)
    exact le_iSup_of_le n (by unfold f q; rw [min_eq_left hn.le])

  have hm : Monotone f := fun i j hij x =>
    ENNReal.ofReal_le_ofReal (min_le_min le_rfl (Nat.cast_le.mpr hij))
  refine ⟨hf.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal (Eventually.of_forall sq_nonneg)).mpr ?_⟩
  simp_rw [he]
  have he' (n : ℕ) : Measurable (f n) := (hf.min continuous_const).measurable.ennreal_ofReal
  rw [lintegral_iSup he' hm]
  refine lt_of_le_of_lt (iSup_le (fun n => ?_)) (show ENNReal.ofReal C < ⊤ from ENNReal.ofReal_lt_top)
  unfold f
  rw [← ofReal_integral_eq_lintegral_ofReal (hi ν n) (.of_forall fun x => le_min (sq_nonneg x) (Nat.cast_nonneg _))]
  exact ENNReal.ofReal_le_ofReal (hl n)

end
end ZilberPink.Transport.Law
