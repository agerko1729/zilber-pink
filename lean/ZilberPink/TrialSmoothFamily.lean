import ZilberPink.TrialSmoothTotal
import ZilberPink.TrialSmoothCommon

/-!
# Simultaneously smoothing finitely many equivariant competitors

All competitors agree off a common compact set. We enlarge that set to obtain
room for averaging. The moved integral bound is uniform in the parameter.
-/

namespace ZilberPink.Energy.Dirichlet.Deformation

open Hermitian Set Filter MeasureTheory TrialSmooth
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {F Ω : Type} [Group F] [TopologicalSpace Ω] {r : ℕ}
    {X : FlatCover F Ω} {ρ : F →* Mat r} {U : Set ℂ}

theorem exists_smooth_competitors (Q : Deformation U) {ι : Type} [Finite ι]
    (H : ι → FlatMetric X ρ) (hi : ∀ i, IntegrableOn (H i).baseDensity X.base)
    {K D : Set ℂ} (hk : IsCompact K) (hkd : K ⊆ interior D) (hd : IsCompact D) (hdx : D ⊆ X.base)
    (he : ∀ p, X.z p ∉ K → ∀ i j, (H i).value p = (H j).value p) {ε : ℝ} (hε : 0 < ε) :
    ∃ G : ι → FlatMetric X ρ, (∀ i, IntegrableOn (G i).baseDensity X.base) ∧
      (∀ p, X.z p ∈ D → ∀ i, Dirichlet.Smooth ((G i).localForm p) (X.z p)) ∧
      (∀ p, X.z p ∉ interior D → ∀ i j, (G i).value p = (G j).value p) ∧
      (∀ i t, (∫ z in (Q.covers X t).base, (Q.reference (G i) t).baseDensity z) ≤
        (∫ z in (Q.covers X t).base, (Q.reference (H i) t).baseDensity z) + ε) ∧
      (∀ i, (∫ z in X.base \ D, (G i).baseDensity z) ≤
        (∫ z in X.base \ D, (H i).baseDensity z) + ε) := by
  obtain ⟨B⟩ := exists_plateau hd X.open_base hdx
  have hs := eventually_all.mpr (fun i => ready (H i) B)
  have hg := eventually_all.mpr (fun i => total_uniform (H i) B (hi i) hε)
  have hc := eventually_all.mpr (fun i => eventually_all.mpr (fun j =>
    common (H i) B (H j) hk hkd (fun p hp => he p hp i j)))
  obtain ⟨n,hn,ht,hn'⟩ := (hs.and (hg.and hc)).exists
  refine ⟨fun i => approx (H i) B n,fun i => TrialSmooth.integrable _ _ n (hi i),
    fun p hp i => approx_smooth _ _ (hn i) hp,fun p hp i j => hn' i j p hp,?_,?_⟩
  · exact fun i t => ht i U Q t X.base X.open_base.measurableSet Subset.rfl
  intro i
  have hS := X.open_base.measurableSet.diff hd.isClosed.measurableSet
  have hm := ht i _ still 0 _ hS diff_subset
  rw [total_still _ _ hS diff_subset,total_still _ _ hS diff_subset] at hm
  exact hm

end
end ZilberPink.Energy.Dirichlet.Deformation
