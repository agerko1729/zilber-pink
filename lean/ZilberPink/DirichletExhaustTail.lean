import ZilberPink.DirichletExhaustCompetitor

/-!
# The reference energy in the discarded part of the plane
-/

namespace ZilberPink.Energy.Dirichlet

open Hermitian Cut Filter MeasureTheory Set
open scoped Topology
noncomputable section

variable {F Ω : Type*} [Group F] [TopologicalSpace Ω] {r : ℕ}
    {X : FlatCover F Ω} {ρ : F →* Mat r} {H K : FlatMetric X ρ} {D : Set ℂ}

theorem AgreesOutside.whole {U : Set ℂ} (h : AgreesOutside H K U) (hu : U ⊆ D)
    (hd : IsCompact D) (hD : D ⊆ X.base) (hi : IntegrableOn K.baseDensity X.base) :
    IntegrableOn H.baseDensity X.base ∧ H.total X.base = H.total D + K.total (X.base \ D) := by
  have he := (h.mono hu).densities hd.isClosed
  have hm := X.open_base.measurableSet.diff hd.isClosed.measurableSet
  have hh : IntegrableOn H.baseDensity X.base := by
    rw [← diff_union_of_subset hD]
    exact ((hi.mono_set diff_subset).congr_fun he.symm hm).union (H.integrableOn hd hD)
  refine ⟨hh,?_⟩
  unfold FlatMetric.total
  rw [← setIntegral_congr_fun hm he,setIntegral_diff hd.isClosed.measurableSet hh hD]
  abel

theorem AgreesOutside.lower {U : Set ℂ} (h : AgreesOutside H K U) (hu : U ⊆ D)
    (hd : IsCompact D) (hD : D ⊆ X.base) (hi : IntegrableOn K.baseDensity X.base) :
    16 * wholeEnergy X ρ - K.total (X.base \ D) ≤ H.total D := by
  obtain ⟨hh,he⟩ := h.whole hu hd hD hi
  have ht := wholeEnergy_le (show H.total X.base / 16 ∈ wholeValues X ρ from ⟨H,hh,rfl⟩)
  linarith only [ht,he]

structure Exhausts (D : ℕ → Set ℂ) (U : Set ℂ) : Prop where
  compact : ∀ n, IsCompact (D n)
  inside : ∀ n, D n ⊆ U
  eventually_interior : ∀ W : Set ℂ, IsCompact W → W ⊆ U → ∀ᶠ n in atTop, W ⊆ interior (D n)

theorem Exhausts.tail {D : ℕ → Set ℂ} (h : Exhausts D X.base) (hi : IntegrableOn K.baseDensity X.base) :
    Tendsto (fun n => K.total (X.base \ D n)) atTop (𝓝 0) := by
  let f := fun n => (D n)ᶜ.indicator K.baseDensity
  have hm (n : ℕ) := (h.compact n).isClosed.measurableSet.compl
  have ht : Tendsto (fun n => ∫ x in X.base, f n x) atTop (𝓝 (∫ _ in X.base, (0:ℝ))) := by
    refine tendsto_integral_of_dominated_convergence K.baseDensity (fun n => hi.1.indicator (hm n)) hi ?_ ?_
    · intro n
      apply Eventually.of_forall
      intro z
      exact (norm_indicator_le_norm_self _ z).trans_eq (Real.norm_of_nonneg (K.baseDensity_nonneg z))
    · filter_upwards [ae_restrict_mem X.open_base.measurableSet] with z hz
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [h.eventually_interior {z} isCompact_singleton (singleton_subset_iff.mpr hz)] with n hn
      have hnot : z ∉ (D n)ᶜ := not_not.mpr (interior_subset (hn (mem_singleton z)))
      exact (indicator_of_notMem hnot _).symm
  have he (n : ℕ) : (∫ x in X.base, f n x) = K.total (X.base \ D n) := by
    rw [show f n = (D n)ᶜ.indicator K.baseDensity from rfl,integral_indicator (hm n),
      Measure.restrict_restrict (hm n),inter_comm]
    rfl
  simpa only [he,integral_zero] using ht

end
end ZilberPink.Energy.Dirichlet
