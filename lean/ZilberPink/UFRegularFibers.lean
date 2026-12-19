import ZilberPink.UFChartBounds
import ZilberPink.ChosenModel

/-!
# Uniformly many components in fibers of a regular map

The integer can depend on the fixed irreducible source locus
and the map. It works for all target points, including empty
fibers. No smoothness or flatness hypothesis is used.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set MvPolynomial PrimeChart

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T] {n m : ℕ}
    {M : ProjectiveModel X n} {N : ProjectiveModel T m} {f : X → T}

def fiberIn (f : X → T) (Y : Subvariety X) (t : T) : Set X := (Y : Set X) ∩ f ⁻¹' {t}

theorem RegularInCharts.closed_fiberIn (hf : M.RegularInCharts N f) (Y : Subvariety X) (t : T) :
    IsClosed (fiberIn f Y t) := by
  letI := N.t1
  exact Y.isClosed.inter (isClosed_singleton.preimage hf.continuous)

private theorem chart_fiber_equations (Y : Subvariety X)
    {U : Set X} {i : Fin n} {j : Fin m} {P D : Fin m → Pol n}
    (hr : ∀ z ∈ U, M.rep z i ≠ 0 ∧ N.rep (f z) j ≠ 0 ∧ ∀ k, eval (M.chart i z) (D k) ≠ 0 ∧
      N.chart j (f z) k = eval (M.chart i z) (P k) / eval (M.chart i z) (D k)) :
    ∃ b : ℕ, ∀ t, ∃ F : Set (Pol n), (∀ p ∈ F, p.totalDegree ≤ b) ∧
      ∀ x ∈ (Y : Set X), x ∈ U → (x ∈ fiberIn f Y t ↔ ∀ p ∈ F, eval (M.chart i x) p = 0) := by
  let d := fun k => max (P k).totalDegree (D k).totalDegree
  refine ⟨Finset.univ.sup d, fun t => ?_⟩
  by_cases hj : N.rep t j = 0
  · refine ⟨{1}, by simp, fun x _ hx => ?_⟩
    have hne : f x ≠ t := fun he => (hr x hx).2.1 (he.symm ▸ hj)
    simp [fiberIn, hne]
  let E := fun k => P k - C (N.chart j t k) * D k
  refine ⟨range E, ?_, fun x hY hx => ?_⟩
  · rintro _ ⟨k, rfl⟩
    refine le_trans ?_ (Finset.le_sup (f := d) (Finset.mem_univ k))
    exact (totalDegree_sub _ _).trans (max_le_max le_rfl ((totalDegree_mul _ _).trans (by simp)))
  have he (k) : eval (M.chart i x) (E k) = 0 ↔ N.chart j (f x) k = N.chart j t k := by
    obtain ⟨hd, hq⟩ := (hr x hx).2.2 k
    rw [hq, div_eq_iff hd]
    simp only [E, map_sub, map_mul, eval_C, sub_eq_zero]
  simp only [fiberIn, mem_inter_iff, mem_preimage, mem_singleton_iff, hY, true_and, forall_mem_range, he]
  exact ⟨fun h _ => by rw [h], fun h => eq_of_chart_eq (hr x hx).2.1 hj (funext h)⟩

theorem RegularInCharts.bound_components_fiberIn (hf : M.RegularInCharts N f) (Y : Subvariety X) :
    ∃ B : ℕ, ∀ t, (maximalMembers (inside (fiberIn f Y t))).Finite ∧
      (maximalMembers (inside (fiberIn f Y t))).ncard ≤ B := by
  classical
  letI := M.noetherian
  have localBound : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∃ B : ℕ, ∀ t, (meeting (fiberIn f Y t) U).ncard ≤ B := by
    intro x
    obtain ⟨U, i, j, P, D, hU, hx, hr⟩ := hf x
    obtain ⟨b, he⟩ := chart_fiber_equations Y hr
    obtain ⟨B, hB⟩ := M.bound_meeting Y hU (fun z hz => (hr z hz).1) b
    refine ⟨U, hU, hx, B, fun t => ?_⟩
    obtain ⟨F, hd, hF⟩ := he t
    exact hB _ (hf.closed_fiberIn Y t) inter_subset_left F hd hF
  choose U ho hu B hB using localBound
  have hcov : Set.univ ⊆ ⋃ x, U x := fun x _ => mem_iUnion.mpr ⟨x, hu x⟩
  obtain ⟨A, hA⟩ := isCompact_univ.elim_finite_subcover U ho hcov
  refine ⟨∑ i : ↥A, B i, fun t => ?_⟩
  have hfin := finite_maximalMembers_inside (hf.closed_fiberIn Y t)
  refine ⟨hfin, ?_⟩
  let R := fun i : ↥A => meeting (fiberIn f Y t) (U i)
  have hsub : maximalMembers (inside (fiberIn f Y t)) ⊆ ⋃ i, R i := by
    intro Z hZ
    obtain ⟨x, hx⟩ := Z.isIrreducible.nonempty
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hA (mem_univ x))
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, hZ, x, hx, hxi⟩
  have hr : ∀ i, (R i).Finite := fun _ => hfin.subset (fun _ h => h.1)
  exact (ncard_le_ncard hsub (finite_iUnion hr)).trans
    ((ncard_iUnion_le_of_fintype R).trans (Finset.sum_le_sum fun i _ => hB i t))

end ZilberPink.Coordinates.ProjectiveModel
