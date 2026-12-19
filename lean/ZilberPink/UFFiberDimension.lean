import ZilberPink.MTPullback
import ZilberPink.UFIsolatedRank
import ZilberPink.UFRegularFibers

/-!
# Lower bound for the dimension of each fiber component

At a regular point of the component away from the others, its local
parameters together with the target coordinates isolate the point.
The resulting rank estimate on the source is bounded using the
algebraic dimension of the image closure.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set Filter Module
open scoped Topology

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T] {n m : ℕ}
    {M : ProjectiveModel X n} {N : ProjectiveModel T m} {f : X → T}

/-- No smoothness, irreducibility of the ambient bases, or properness
of the map is required. -/
theorem RegularInCharts.fiber_dim (hf : M.RegularInCharts N f) {Y Z : Subvariety X} {t : T}
    (hZ : Z ∈ maximalMembers (inside (fiberIn f Y t))) :
    sdim Y - sdim (hf.imageClosure Y) ≤ sdim Z := by
  letI := M.noetherian
  obtain ⟨A, hA, hnA, he⟩ := exists_component_isolation (hf.closed_fiberIn Y t) hZ
  obtain ⟨D, hD, hnD, hreg⟩ := M.generic_immersedPlot_on Z
  obtain ⟨x, hxZ, hxA, hxD⟩ := Z.isIrreducible.2 Aᶜ Dᶜ hA.isOpen_compl hD.isOpen_compl
    (not_subset.mp hnA) (not_subset.mp hnD)
  obtain ⟨B⟩ := hreg x hxZ hxD
  obtain ⟨hxY, hxt⟩ := hZ.1 hxZ
  obtain ⟨i, j, L, hi, hL, hn⟩ := hf.holomorphicInCharts x
  let F := N.chart j ∘ f
  let Q := B.q ∘ M.chart B.j
  have hF : M.GermAnalytic F x := ⟨i, hi, L, hL, hn.mono fun _ h => h.2⟩
  have hQ : M.GermAnalytic Q x := B.toLocalPlot.germAnalytic_parameters
  have hj : M.Near x (fun y => N.rep (f y) j ≠ 0) := hn.mono fun _ h => h.1
  have hiso : M.Near x (fun y => y ∈ (Y : Set X) → F y = F x → Q y = Q x → y = x) := by
    refine (hj.and ((M.near_of_isOpen hA.isOpen_compl hxA).and B.recovers)).mono ?_
    intro y hy hyY hyF hyQ
    have hyt : f y = t := (eq_of_chart_eq hy.1 hj.self hyF).trans hxt
    have hyZ := (he ⟨hyY, hyt⟩).resolve_right hy.2.1
    exact (hy.2.2 hyZ).2.symm.trans ((congrArg B.g (hyQ.trans B.origin)).trans B.center)
  obtain ⟨y, C, hy, hr⟩ := exists_full_rank_on hxY hF hQ hiso hj
  have ht : ∀ᶠ v in 𝓝 0, (f ∘ C.g) v ∈ (hf.imageClosure Y : Set T) :=
    C.lands.mono fun v hv => subset_closure ⟨C.g v, hv, rfl⟩
  have hk := N.plot_rank_le_sdim (hf.imageClosure Y) (hf.preservesPlots C.plot)
    (show N.rep (f (C.g 0)) j ≠ 0 by rwa [C.center]) ht
  change (finrank ℂ (fderiv ℂ (F ∘ C.g) 0).toLinearMap.range : ℤ) ≤ sdim (hf.imageClosure Y) at hk
  unfold sdim at hk ⊢
  omega

end ZilberPink.Coordinates.ProjectiveModel
