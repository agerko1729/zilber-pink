import ZilberPink.YPVariation

/-!
# The affine line without finite punctures
-/

namespace ZilberPink.Coordinates.AffineLine

open PathCover Set Energy.Hermitian Energy.Cut

theorem simplyConnected_empty : SimplyConnectedSpace (punctured ∅) := by
  have he : punctured ∅ = (univ : Set ℂ) := by simp [punctured]
  rw [he]
  haveI : ContractibleSpace (univ : Set ℂ) := (convex_univ : Convex ℝ (univ : Set ℂ)).contractibleSpace univ_nonempty
  infer_instance

variable {r : ℕ} (V : Variation (model ∅) r) (w : punctured ∅)

theorem loop_finite_empty : (range (V.loopMatrices (classicalLine ∅) w)).Finite := by
  haveI := simplyConnected_empty
  haveI : Subsingleton (FundamentalGroup (punctured ∅) w) :=
    inferInstanceAs (Subsingleton (Path.Homotopic.Quotient w w))
  exact finite_range _

theorem period_zero_empty : V.data.p (whole (Space ∅)) = 0 := by
  let w : punctured ∅ := ⟨0, by simp⟩
  exact (V.loopMatrices_finite_iff_period (smooth ∅) (classicalLine ∅) w).mp (loop_finite_empty V w)

theorem zero_mem_empty : 0 ∈ wholeValues (puncturedCover ∅ w) (V.loopMatrices (classicalLine ∅) w) := by
  obtain ⟨M, hm⟩ := exists_zero_density (X := puncturedCover ∅ w) (loop_finite_empty V w)
  exact ⟨M, by rw [hm]; exact MeasureTheory.integrableOn_zero, by simp [FlatMetric.total, hm]⟩

end ZilberPink.Coordinates.AffineLine
