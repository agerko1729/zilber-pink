import ZilberPink.AffineDensity
import ZilberPink.AffinePiece
import ZilberPink.ComplexPoints

namespace ZilberPink.Coordinates.ProjectiveModel

open Filter Set
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n : ℕ} (M : ProjectiveModel X n)
    {Y : Subvariety X} {D : Set X}

/-- On every standard chart meeting the subvariety, a proper closed
condition admits a polynomial equation outside the chart prime. -/
theorem exists_chart_separator {j : Fin n} (hj : ∃ x ∈ (Y : Set X), M.rep x j ≠ 0)
    (hD : IsClosed D) (hn : ¬ (Y : Set X) ⊆ D) :
    ∃ p : MvPolynomial (Fin n) ℂ, p ∉ (M.chartPrime j Y hj).asIdeal ∧
      ∀ x ∈ D, M.rep x j ≠ 0 → MvPolynomial.eval (M.chart j x) p = 0 := by
  have hclosed : IsClosed {x | M.rep x j = 0} := by
    simpa using M.isClosed_chart_equation j 1
  have h : ¬ (Y : Set X) ⊆ D ∪ {x | M.rep x j = 0} := by
    intro hsub
    obtain ⟨x, hx, hxj⟩ := hj
    exact hxj (((isPreirreducible_iff_isClosed_union_isClosed.mp Y.isIrreducible.2)
      _ _ hD hclosed hsub).resolve_left hn hx)
  obtain ⟨y, hy, hy'⟩ := not_subset.mp h
  have hyj : M.rep y j ≠ 0 := fun he => hy' (Or.inr he)
  obtain ⟨C, hC, he⟩ := (M.closed_iff D).mp hD
  obtain ⟨A, hA⟩ := hC.1
  have hiff (x : X) (hxj : M.rep x j ≠ 0) :
      x ∈ D ↔ ∀ p ∈ A, MvPolynomial.eval (M.chart j x) p = 0 := by
    rw [he, mem_preimage, M.cone_chart hxj hC, hA]
    rfl
  have hne := mt (hiff y hyj).mpr (fun he => hy' (Or.inl he))
  push Not at hne
  obtain ⟨p, hp, hv⟩ := hne
  exact ⟨p, fun h => hv ((M.mem_chartPrime j Y hj p).mp h y hy hyj),
    fun x hx hxj => (hiff x hxj).mp hx p hp⟩

/-- Every nonempty relative Zariski open of an irreducible
subvariety is dense in its classical topology. -/
theorem closure_diff (hD : IsClosed D) (hn : ¬ (Y : Set X) ⊆ D) :
    closure (M.value ⁻¹' ((Y : Set X) \ D)) = M.value ⁻¹' (Y : Set X) := by
  apply Subset.antisymm
    (closure_minimal (preimage_mono diff_subset) (Y.isClosed.preimage M.continuous_value))
  intro u hu
  apply mem_closure_iff_frequently.mpr
  intro h
  let x := M.value u
  obtain ⟨j, hxj, U, hU, hsub⟩ :=
    (M.eventually_point_iff x (fun v => M.value v ∉ (Y : Set X) \ D)).mp h
  have hj : ∃ x ∈ (Y : Set X), M.rep x j ≠ 0 := ⟨x, hu, hxj⟩
  obtain ⟨p, hp, he⟩ := M.exists_chart_separator hj hD hn
  have hf := PrimeChart.frequently_mem_locus_ne (M.chartPrime j Y hj)
    (M.affinePiece_subset j Y hj ⟨x, hu, hxj, rfl⟩) hp
  obtain ⟨v, ⟨hv, hne⟩, hmem, hrec⟩ :=
    (hf.and_eventually (Filter.inter_mem hU (M.eventually_affinePiece j Y hj hxj))).exists
  obtain ⟨y, hy, hyj, rfl⟩ := hrec hv
  exact hsub y hyj hmem ⟨hy, fun hyD => hne (he y hyD hyj)⟩

end ZilberPink.Coordinates.ProjectiveModel
