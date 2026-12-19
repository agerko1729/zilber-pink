import ZilberPink.ABOCover
import ZilberPink.SmoothImmersion

/-!
# Only omitted points need boundary coordinates

Smooth base points have ordinary analytic charts with
no punctured coordinates.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set Filter Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ}
    {M : ProjectiveModel X n} (hs : M.Smooth)

include hs in
theorem interior_boundaryCoordinates (x : X) : Nonempty (M.BoundaryCoordinates M.point (M.point x)) := by
  let d := (Order.height (whole X)).toNat
  obtain ⟨L⟩ := hs.2.immersedPlot x
  have hj := L.chart.self_of_nhds
  have ha := L.plot.analytic_chart hj
  rw [L.center] at hj
  let c := fun t : M.Points => (L.q (M.chart L.j (M.value t)),(0 : Vec 0))
  have hc : ContinuousAt c (M.point x) :=
    (L.analytic.continuousAt.comp_of_eq (M.continuousAt_chart hj) rfl).prodMk continuousAt_const
  let F := fun t : Vec d × Vec 0 => M.chart L.j (L.g t.1)
  have hf : AnalyticAt ℂ F 0 := ha.comp_of_eq analyticAt_fst rfl
  refine ⟨⟨d,0,L.j,c,by simp [c,L.origin],hc,F,hf,?_,?_⟩⟩
  · have ht : Tendsto (Prod.fst : Vec d × Vec 0 → Vec d) (𝓝 0) (𝓝 0) := continuous_fst.tendsto _
    filter_upwards [ht.eventually L.chart] with t ht
    exact ⟨fun _ i => Fin.elim0 i,fun _ => ⟨L.g t.1,mem_univ _,ht,rfl⟩⟩
  apply (M.eventually_point_iff _ _).mpr
  refine L.recovers.mono fun u hu y hy => ?_
  have he : y = u := congrArg M.value hy
  subst y
  obtain ⟨hu,hq⟩ := hu (mem_univ _)
  exact ⟨hu,(congrArg (M.chart L.j) hq).symm⟩

include hs in
theorem exists_boundary_cover_of_omitted {T : Type} [TopologicalSpace T]
    {f : M.Points → T} (hf : IsInducing f) (hk : IsCompact (closure (range f)))
    (ht : ∀ t ∈ closure (range f), t ∉ range f → Nonempty (M.BoundaryCoordinates (f ∘ M.point) t)) :
    ∃ C : Finset M.BoundaryChart, ∀ y, ∃ D ∈ C, y ∈ D.covered := by
  classical
  have hc (t : T) : ∃ D : M.BoundaryChart, t ∈ closure (range f) →
      ∀ᶠ s in 𝓝 t, ∀ y, f (M.point y) = s → y ∈ D.covered := by
    by_cases h : t ∈ closure (range f)
    · by_cases hu : t ∈ range f
      · obtain ⟨x,rfl⟩ := hu
        obtain ⟨D,hD⟩ := (Classical.choice (interior_boundaryCoordinates hs (M.value x))).exists_chart
        change {u | ∀ y, M.point y = u → y ∈ D.covered} ∈ 𝓝 x at hD
        rw [hf.nhds_eq_comap] at hD
        obtain ⟨U,hU,he⟩ := mem_comap.mp hD
        refine ⟨D,fun _ => ?_⟩
        filter_upwards [hU] with u hu y hy
        exact he (show M.point y ∈ f ⁻¹' U by rwa [mem_preimage,hy]) y rfl
      obtain ⟨D,hD⟩ := (Classical.choice (ht t h hu)).exists_chart
      exact ⟨D,fun _ => hD⟩
    obtain ⟨D,_⟩ := (Classical.choice (interior_boundaryCoordinates hs (Classical.choice inferInstance))).exists_chart
    exact ⟨D,fun ht => (h ht).elim⟩
  choose D hD using hc
  let W := fun t => {s | ∀ y, f (M.point y) = s → y ∈ (D t).covered}
  obtain ⟨E,_,he⟩ := hk.elim_nhds_subcover W hD
  refine ⟨E.image D,fun y => ?_⟩
  obtain ⟨t,ht,hy⟩ := mem_iUnion₂.mp (he (subset_closure (mem_range_self (M.point y))))
  exact ⟨D t,Finset.mem_image.mpr ⟨t,ht,rfl⟩,hy y rfl⟩

end
end ZilberPink.Coordinates.ProjectiveModel
