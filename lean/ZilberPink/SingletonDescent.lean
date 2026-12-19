import ZilberPink.SingletonPrecision

/-!
# Descent of a fixed point via singleton loci

For each ultrafilter we may choose different representatives.
Using the uniform separation exponent, any two choices at
adjacent costs eventually agree. Their common limit must
therefore itself be an arithmetic point.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Filter Set Precision
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {I : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {j : Fin n} {y b : ℕ → X}

theorem StableOverAlgebraics.defined_of_singletons (hM : M.StableOverAlgebraics)
    {x : X} (hj : M.rep x j ≠ 0)
    (h : ∀ (I : Ultrafilter ℕ), (I : Filter ℕ) ≤ atTop → ∀ k : ℕ,
      ∃ (g : ℝ) (b : ℕ → X) (B : BaseLocus (M := M) I id j (M.pointsOf b) b),
        (k : ℝ) ≤ g ∧ M.BaseSamples I id g j (M.pointsOf b) b ∧ B.Y =ᶠ[(I : Filter ℕ)] M.pointsOf b ∧
        ∀ i, Negligible I id g (fun a => M.chart j x i - M.chart j (b a) i)) :
    Chow.DefinedOverAlgebraics M.chow {x} := by
  classical
  obtain ⟨c,hs⟩ := hM.exists_separated_tests
  let P := fun a t => M.Approximates j x c a t ∧ M.Approximates j x c (a-1) t
  have he : ∀ᶠ a in atTop, ∃ t, P a t := by
    apply Filter.mem_iff_ultrafilter.mpr
    intro I hI
    obtain ⟨g,b,B,hg,hb,hB,hc⟩ := h I hI (c+1)
    exact (B.approximates hB hM hI hg hb hc).mono fun a ha => ⟨b a,ha⟩
  let f := fun a => if h : ∃ t, P a t then h.choose else x
  have hf : ∀ᶠ a in atTop, P a (f a) := by
    filter_upwards [he] with a ha
    rw [show f a = ha.choose from dif_pos ha]
    exact ha.choose_spec
  have hf' : ∀ᶠ a in atTop, M.Approximates j x c a (f (a+1)) := by
    filter_upwards [(tendsto_add_atTop_nat 1).eventually hf] with a ha
    simpa only [Nat.add_sub_cancel] using ha.2
  have h₀ := hf.mono fun _ h => h.1
  have hEq : ∀ᶠ a in atTop, f (a+1) = f a := by
    apply Filter.mem_iff_ultrafilter.mpr
    intro I hI
    obtain ⟨g,b,B,hg,hb,hB,hc⟩ := h I hI (c+1)
    have ht := (B.approximates hB hM hI hg hb hc).mono fun _ h => h.1
    exact (B.unique_approximation hB hM hs hI ht (hf'.filter_mono hI)).trans
      (B.unique_approximation hB hM hs hI ht (h₀.filter_mono hI)).symm
  obtain ⟨s,hs⟩ := eventually_atTop.mp (hEq.and h₀)
  have hk : ∀ a ≥ s, f a = f s := by
    intro a ha
    induction a,ha using Nat.le_induction with
    | base => rfl
    | succ a ha ih => exact (hs _ ha).1.trans ih
  have ht : Tendsto (M.chart j ∘ f) atTop (𝓝 (M.chart j x)) :=
    tendsto_of_negligible_coords ⟨Nat.cast_nonneg _,tendsto_id⟩ tendsto_const_nhds (approximates_negligible h₀)
  have hw : Tendsto (M.chart j ∘ f) atTop (𝓝 (M.chart j (f s))) :=
    tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨s,fun a ha => congrArg (M.chart j) (hk a ha).symm⟩)
  have hr := (hs s le_rfl).2
  have hx := eq_of_chart_eq hj hr.1 (tendsto_nhds_unique ht hw)
  rw [hx]
  exact hM.defined_of_chartBounded hr.2.1

end ZilberPink.Coordinates.ProjectiveModel
