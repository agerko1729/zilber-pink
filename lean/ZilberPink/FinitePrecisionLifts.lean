import ZilberPink.ComparisonGerm
import ZilberPink.LieInclusion
import ZilberPink.MarkedDescent

/-!
# Lifting the larger orbit directions in a marked comparison

In a single marked patch, a group containing the point groups
locally on the larger subvariety contains a group that realizes
its generic orbit rank at the central flag. It suffices to lift
the containing group's Lie directions through the marking map.

On a connected marked part of a plot cover one can instead specify
a maximal point group there. It is a largest group and computes the
generic orbit rank at every flag on that part of the plot.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Set Module
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
  {M : ProjectiveModel X n} (V : Variation M r) {Y : Subvariety X}

/-- Inclusion maximality on one marked chart is enough. The rank
at a flag anywhere on that chart is the global orbit dimension. -/
theorem maximal_on_marked_chart (C : ConnectedPlotCover (Y : Set X)) (ha : C.Analytic M)
    (j : C.index) {U : Set (Vec (C.chart j).d)} (ho : IsOpen U) (hc : IsConnected U)
    (hsub : U ⊆ (C.chart j).U) {i : X} (hi : ∀ t ∈ U, (C.chart j).f t ∈ V.patch i)
    {u : Vec (C.chart j).d} (hu : u ∈ U)
    (hm : ∀ t ∈ U, V.markedGroup i ((C.chart j).f u) ⊆ V.markedGroup i ((C.chart j).f t) →
      V.markedGroup i ((C.chart j).f t) ⊆ V.markedGroup i ((C.chart j).f u)) :
    finrank ℂ (V.chartLieSpace (hi u hu)) = V.data.g Y ∧
      ∀ t ∈ U, V.markedGroup i ((C.chart j).f t) ⊆ V.markedGroup i ((C.chart j).f u) ∧
        Filtered.rank (parabolicSpace V.label (V.H i ((C.chart j).f t)))
          (V.chartLieSpace (hi u hu)) = V.data.a Y := by
  obtain ⟨v, hv, hg, hr⟩ := V.exists_largest_on_marked_chart C ha j ho hc hsub hi
  have huv := (hr u hu).1
  have hvu := hm v hv huv
  have he : V.chartLieSpace (hi u hu) = V.chartLieSpace (hi v hv) :=
    le_antisymm (lieSpace_mono _ _ huv) (lieSpace_mono _ _ hvu)
  rw [he]
  exact ⟨hg, fun t ht => ⟨(hr t ht).1.trans hvu, (hr t ht).2⟩⟩

/-- A point with maximal global Lie dimension is inclusion maximal
among marked point groups from the same subvariety. -/
theorem maximal_of_group_dimension {i u t : X} (hu : u ∈ V.patch i) (ht : t ∈ V.patch i)
    (htY : t ∈ (Y : Set X)) (hm : V.dimPointLie u = V.data.g Y)
    (hle : V.markedGroup i u ⊆ V.markedGroup i t) : V.markedGroup i t ⊆ V.markedGroup i u := by
  have hl : V.chartLieSpace hu ≤ V.chartLieSpace ht := lieSpace_mono _ _ hle
  have hd : finrank ℂ (V.chartLieSpace ht) ≤ finrank ℂ (V.chartLieSpace hu) := by
    rw [← V.chart_finrank ht, ← V.chart_finrank hu]
    change V.dimPointLie t ≤ V.dimPointLie u
    rw [hm]
    exact (V.group_isGreatest Y).2 ⟨t, htY, rfl⟩
  have he := Submodule.eq_of_le_of_finrank_eq hl (le_antisymm (Submodule.finrank_mono hl) hd)
  exact (V.markedGroup_rational hu).pointGroup_subset_of_lie (V.polarized i t ht).basis he.ge

namespace MarkedGraph

variable {V} (q : V.MarkedGraph Y)

omit [IrreducibleSpace X] in
theorem base_zero_mem : q.base 0 ∈ (Y : Set X) := by
  simpa only [q.center] using q.lands.self_of_nhds

/-- Only the image modulo the central flag stabilizer matters. -/
theorem lifts_of_rank {y : X} (hy : y ∈ (Y : Set X)) (hi : y ∈ V.patch q.i)
    (hxy : V.markedGroup q.i (q.base 0) ⊆ V.markedGroup q.i y)
    (hr : Filtered.rank (parabolicSpace V.label (V.H q.i (q.base 0))) (V.chartLieSpace hi) =
      V.data.a Y)
    (hl : V.chartLieSpace hi ≤ (tangentMap q.Ψ).range ⊔ parabolicSpace V.label (V.H q.i (q.base 0))) :
    q.Lifts := by
  refine ⟨y, hy, hi, hxy, hr, fun T hT => ?_⟩
  obtain ⟨_, ⟨v, rfl⟩, A, hA, he⟩ := Submodule.mem_sup.mp (hl hT)
  change tangent q.Ψ v + A = T at he
  exact ⟨v, by rwa [← he, add_sub_cancel_left]⟩

/-- On a relative classical neighborhood it suffices to lift the
Lie directions at points with maximal Lie dimension. -/
theorem lifts_of_near_max_lie (hc : AnalyticCover M (Y : Set X))
    (hl : M.Near (q.base 0) (fun y => y ∈ (Y : Set X) → ∀ hi : y ∈ V.patch q.i,
      V.dimPointLie y = V.data.g Y →
        V.chartLieSpace hi ≤ (tangentMap q.Ψ).range ⊔ parabolicSpace V.label (V.H q.i (q.base 0)))) :
    q.Lifts := by
  obtain ⟨y, hy, hi, h, hxy, hg, _, hr⟩ := V.exists_max_group_near hc q.base_zero_mem q.mem hl
  exact q.lifts_of_rank hy hi hxy hr (h hy hi hg)

/-- Local containment in a single rational group suffices. There
is no maximality or dimension assumption on that group. -/
theorem lifts_of_near_group (hc : AnalyticCover M (Y : Set X)) {G : Set (Mat r)}
    (hG : RationalGroup G)
    (hg : M.Near (q.base 0) (fun y => y ∈ (Y : Set X) → y ∈ V.patch q.i → V.markedGroup q.i y ⊆ G))
    (hl : lieSpace hG ≤ (tangentMap q.Ψ).range) : q.Lifts :=
  q.lifts_of_near_max_lie hc (hg.mono fun _ h hy hi _ =>
    (lieSpace_mono (V.markedGroup_rational hi) hG (h hy hi)).trans (hl.trans le_sup_left))

/-- Containment on a single connected marked open part of a cover
plot suffices, even if its image contains no neighborhood in Y. -/
theorem lifts_of_chart_group (C : ConnectedPlotCover (Y : Set X)) (ha : C.Analytic M)
    (j : C.index) {U : Set (Vec (C.chart j).d)} (ho : IsOpen U) (hc : IsConnected U)
    (hsub : U ⊆ (C.chart j).U) (hi : ∀ t ∈ U, (C.chart j).f t ∈ V.patch q.i)
    {t : Vec (C.chart j).d} (ht : t ∈ U) (he : (C.chart j).f t = q.base 0)
    {G : Set (Mat r)} (hG : RationalGroup G)
    (hg : ∀ v ∈ U, V.markedGroup q.i ((C.chart j).f v) ⊆ G)
    (hl : lieSpace hG ≤ (tangentMap q.Ψ).range) : q.Lifts := by
  obtain ⟨u, hu, _, h⟩ := V.exists_largest_on_marked_chart C ha j ho hc hsub hi
  obtain ⟨hxy, hr⟩ := h t ht
  rw [he] at hxy hr
  exact q.lifts_of_rank (C.lands j (hsub hu)) (hi u hu) hxy hr
    ((lieSpace_mono (V.markedGroup_rational (hi u hu)) hG (hg u hu)).trans (hl.trans le_sup_left))

/-- The specified maximal point group itself gives the witness. -/
theorem lifts_of_maximal_on_chart (C : ConnectedPlotCover (Y : Set X)) (ha : C.Analytic M)
    (j : C.index) {U : Set (Vec (C.chart j).d)} (ho : IsOpen U) (hc : IsConnected U)
    (hsub : U ⊆ (C.chart j).U) (hi : ∀ t ∈ U, (C.chart j).f t ∈ V.patch q.i)
    {t u : Vec (C.chart j).d} (ht : t ∈ U) (he : (C.chart j).f t = q.base 0) (hu : u ∈ U)
    (hm : ∀ v ∈ U, V.markedGroup q.i ((C.chart j).f u) ⊆ V.markedGroup q.i ((C.chart j).f v) →
      V.markedGroup q.i ((C.chart j).f v) ⊆ V.markedGroup q.i ((C.chart j).f u))
    (hl : V.chartLieSpace (hi u hu) ≤ (tangentMap q.Ψ).range) : q.Lifts := by
  obtain ⟨hxy, hr⟩ := (V.maximal_on_marked_chart C ha j ho hc hsub hi hu hm).2 t ht
  rw [he] at hxy hr
  exact q.lifts_of_rank (C.lands j (hsub hu)) (hi u hu) hxy hr (hl.trans le_sup_left)

/-- When the center already has maximal Lie dimension, its own
group gives the witness. Only a rank cover is needed. -/
theorem lifts_of_max_center (hc : V.HasRankCover Y)
    (hg : V.dimPointLie (q.base 0) = V.data.g Y)
    (hl : V.chartLieSpace q.mem ≤ (tangentMap q.Ψ).range) : q.Lifts :=
  q.lifts_of_rank q.base_zero_mem q.mem Subset.rfl
    ((V.chart_orbitRank q.mem).symm.trans (V.orbit_of_max_group hc q.base_zero_mem hg))
    (hl.trans le_sup_left)

end MarkedGraph
end ZilberPink.Coordinates.Variation
