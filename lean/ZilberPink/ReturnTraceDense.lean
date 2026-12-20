import ZilberPink.ACPLocus
import ZilberPink.GenericFibers

/-!
# Analytic continuation on an irreducible algebraic set

The relative form of the continuation argument of CompactCurve
allows simultaneous avoidance of proper analytic and algebraic
equations in the Baire argument of GenericFibers.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set Filter Topology
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n} {A Y : Set X}

theorem PlotAnalyticSet.subset_of_near_within (hA : M.PlotAnalyticSet A)
    (hc : AnalyticCover M Y) {x : X} (hx : x ∈ Y) (hn : M.Near x (fun y => y ∈ Y → y ∈ A)) : Y ⊆ A := by
  obtain ⟨C, ha⟩ := hc
  obtain ⟨i, u, hu, rfl⟩ := C.covers hx
  let good := fun j => MapsTo (C.chart j).f (C.chart j).U A
  have hi : good i := by
    apply hA.continue_on (ha i).2.1.isPreconnected (ha i).2.2 hu
    have hv : ∀ᶠ v in 𝓝 (0 : Vec (C.chart i).d), (C.chart i).f (u + v) ∈ Y → (C.chart i).f (u + v) ∈ A :=
      ((ha i).2.2 u hu).eventually_of_near (P := fun z => z ∈ Y → z ∈ A) (by simpa using hn)
    have ht : Tendsto (fun y => y - u) (𝓝 u) (𝓝 0) := by
      simpa using (continuous_id.sub continuous_const :
        Continuous (fun y : Vec (C.chart i).d => y - u)).tendsto u
    filter_upwards [ht.eventually hv,(ha i).1.eventually_mem hu] with y hy hy'
    simpa only [add_sub_cancel] using hy (by simpa using C.lands i hy')
  have edge (j k : C.index) (e : (C.chart j).overlaps (C.chart k)) (hk : good k) : good j := by
    obtain ⟨T, hT, ⟨z, hz⟩, hs⟩ := e
    apply hA.continue_on (ha j).2.1.isPreconnected (ha j).2.2 z.property
    filter_upwards [((ha j).1.isOpenMap_subtype_val T hT).mem_nhds ⟨z, hz, rfl⟩] with y hy
    obtain ⟨t, ht, rfl⟩ := hy
    obtain ⟨v, hv, he⟩ := hs t ht
    rw [← he]
    exact hk hv
  have path (j k : C.index) : good k → good j := by
    have hp := C.connected j k
    induction hp with
    | refl => exact id
    | tail _ e ih => exact fun hk => ih (edge _ _ e hk)
  intro y hy
  obtain ⟨j, t, ht, rfl⟩ := C.covers hy
  exact path j i hi ht

theorem closure_diff_analytic (hA : M.PlotAnalyticSet A) (hc : IsClosed (M.value ⁻¹' A))
    {Y : Subvariety X} (hn : ¬ (Y : Set X) ⊆ A) :
    closure (M.value ⁻¹' ((Y : Set X) \ A)) = M.value ⁻¹' (Y : Set X) := by
  refine Subset.antisymm (closure_minimal (preimage_mono Set.diff_subset) (Y.isClosed.preimage M.continuous_value)) ?_
  intro x hx
  by_contra he
  let U := (closure (M.value ⁻¹' ((Y : Set X) \ A)))ᶜ
  obtain ⟨D,hD,hd,hY⟩ := M.exists_analyticCover_diff Y
  have hv := M.closure_diff hD hd
  obtain ⟨y,hy,hy'⟩ := mem_closure_iff.mp (hv.symm ▸ hx) U isClosed_closure.isOpen_compl he
  have ht : M.Near (M.value y) (fun w => w ∈ (Y : Set X) \ D → w ∈ A) := by
    refine ((M.eventually_point_iff (M.value y) (· ∈ U)).mp (isClosed_closure.isOpen_compl.mem_nhds hy)).mono fun w hw h => ?_
    by_contra hk
    exact hw (subset_closure ⟨h.1,hk⟩)
  have hh := closure_minimal (preimage_mono (hA.subset_of_near_within hY hy' ht)) hc
  rw [hv] at hh
  exact hn (fun z hz => hh (a := M.point z) hz)

variable (M)

theorem exists_avoiding_analytic [LocallyCompactSpace M.Points] (Y : Subvariety X)
    {S : Set (Set X)} (hc : S.Countable) (h : ∀ D ∈ S, IsClosed (M.value ⁻¹' D) ∧ closure (M.value ⁻¹' ((Y : Set X) \ D)) = M.value ⁻¹' (Y : Set X)) :
    ∃ x ∈ (Y : Set X), x ∉ ⋃₀ S := by
  let A := M.value ⁻¹' (Y : Set X)
  haveI : LocallyCompactSpace A := (Y.isClosed.preimage M.continuous_value).locallyCompactSpace
  haveI : Countable S := hc.to_subtype
  obtain ⟨x,hx⟩ := Y.isIrreducible.1
  haveI : Nonempty A := ⟨⟨M.point x,hx⟩⟩
  let V := fun D : S => (M.value ∘ (Subtype.val : A → M.Points)) ⁻¹' D.valᶜ
  have ho (D : S) : IsOpen (V D) :=
    (h _ D.property).1.isOpen_compl.preimage continuous_subtype_val
  have hd (D : S) : Dense (V D) := by
    intro t
    rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image]
    have he : Subtype.val '' V D = M.value ⁻¹' ((Y : Set X) \ D.val) := by
      ext w
      exact ⟨fun ⟨s,hs,he⟩ => he ▸ ⟨s.property,hs⟩,fun hw => ⟨⟨w,hw.1⟩,hw.2,rfl⟩⟩
    rw [he,(h _ D.property).2]
    exact t.property
  obtain ⟨t,ht⟩ := (dense_iInter_of_isOpen ho hd).nonempty
  exact ⟨M.value t.val,t.property,fun ⟨D,hD,hw⟩ => mem_iInter.mp ht ⟨D,hD⟩ hw⟩

end ZilberPink.Coordinates.ProjectiveModel
