import ZilberPink.GenericImmersion
import ZilberPink.ProjectiveConnected
import ZilberPink.RegularControl
import ZilberPink.SubsetMaxima

/-!
# Generic groups and orbit dimensions without a dominating model

Only the regular open needs a connected analytic cover. A path
from any singular center to that open yields an upper bound
there in a common flat marking. Thus the maxima on the regular
open control the whole subvariety.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Set Module
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n r : ℕ} {M : ProjectiveModel X n} (V : Variation M r)
    {Y : Subvariety X} {x i : X} {E : Set X} (hs : M.Smooth)
    (hE : IsClosed E) (hn : ¬ (Y : Set X) ⊆ E)
    (hreg : ∀ y ∈ (Y : Set X), y ∉ E → Nonempty (M.ImmersedPlot Y y (Order.height Y).toNat))

include hs hE hn hreg in
theorem ranksDominated_diff : V.RanksDominated Y ((Y : Set X) \ E) := by
  refine ⟨diff_subset, fun x hx => ?_⟩
  obtain ⟨y, hy, hyE, hi, hle, hr, _⟩ := V.regular_control hs hx (V.covers x) hE hn hreg
  obtain ⟨hg, ha⟩ := V.rank_le_of_marked_subset (V.covers x) hi hle
  exact ⟨y, ⟨hy, hyE⟩, hg, ha.trans_eq hr⟩

include hs in
theorem regular_control_max (hx : x ∈ (Y : Set X)) (hi : x ∈ V.patch i)
    (hE : IsClosed E) (hn : ¬ (Y : Set X) ⊆ E)
    (hreg : ∀ y ∈ (Y : Set X), y ∉ E → Nonempty (M.ImmersedPlot Y y (Order.height Y).toNat)) :
    ∃ y ∈ (Y : Set X) \ E, ∃ hy : y ∈ V.patch i,
      V.dimPointLie y = V.data.g Y ∧ V.pointOrbitRank y = V.data.a Y ∧ V.GroupPath Y x y ∧
      V.markedGroup i x ⊆ V.markedGroup i y ∧
      Filtered.rank (parabolicSpace V.label (V.H i x)) (V.chartLieSpace hy) = V.data.a Y ∧
      M.point x ∈ closure (V.orbitSheet Y i (V.markedGroup i y) E) := by
  obtain ⟨y, hy, hyE, hj, hle, hr, hcl, hp, hgg⟩ := V.regular_control hs hx hi hE hn hreg
  have hc := M.analyticCover_diff hE (fun y hy he =>
    ⟨_, (hreg y hy he).map (fun P => P.toLocalPlot)⟩)
  obtain ⟨hg, ha⟩ := V.maxima_of_groupGerm (V.ranksDominated_diff hs hE hn hreg) hc ⟨hy, hyE⟩ hj hgg
  exact ⟨y, ⟨hy, hyE⟩, hj, hg, ha, hp, hle, hr.trans ha, hcl⟩

include hs in
theorem orbit_of_max_group_smooth (hx : x ∈ (Y : Set X)) (hm : V.dimPointLie x = V.data.g Y) :
    V.pointOrbitRank x = V.data.a Y := by
  obtain ⟨E, hE, hn, hreg⟩ := M.generic_immersedPlot Y
  have hi := V.covers x
  obtain ⟨y, _, hy, hg, _, _, hle, hr, _⟩ := V.regular_control_max hs hx hi hE hn hreg
  have he : V.chartLieSpace hi = V.chartLieSpace hy :=
    Submodule.eq_of_le_of_finrank_eq (lieSpace_mono (V.markedGroup_rational hi) (V.markedGroup_rational hy) hle)
      ((V.chart_finrank hi).symm.trans (hm.trans (hg.symm.trans (V.chart_finrank hy))))
  rw [V.chart_orbitRank hi, he, hr]

include hs in
theorem domain_eq_smooth {Z : Subvariety X} (hle : Z ≤ Y) (hg : V.data.g Z = V.data.g Y) :
    V.data.a Z = V.data.a Y := by
  apply le_antisymm (V.domain_mono hle)
  obtain ⟨x, hx, he⟩ := (V.group_isGreatest Z).1
  exact (V.domain_isGreatest Z).2 ⟨x, hx, V.orbit_of_max_group_smooth hs (hle hx) (he.trans hg)⟩

include hs in
theorem exists_maxima_near (hx : x ∈ (Y : Set X)) {P : X → Prop} (hp : M.Near x P) :
    ∃ y ∈ (Y : Set X), P y ∧ V.dimPointLie y = V.data.g Y ∧ V.pointOrbitRank y = V.data.a Y := by
  obtain ⟨E, hE, hn, hreg⟩ := M.generic_immersedPlot Y
  have h : M.point x ∈ closure (M.value ⁻¹' ((Y : Set X) \ E)) := by rwa [M.closure_diff hE hn]
  have hp' := (M.eventually_point_iff x (fun v => M.Near (M.value v) P)).mpr hp.near
  obtain ⟨y, hy, hy'⟩ := ((mem_closure_iff_frequently.mp h).and_eventually hp').exists
  have hc := M.analyticCover_diff hE (fun y hy he =>
    ⟨_, (hreg y hy he).map (fun P => P.toLocalPlot)⟩)
  obtain ⟨z, hz, hp⟩ := V.exists_maxima_near_of_subset (V.ranksDominated_diff hs hE hn hreg) hc hy hy'
  exact ⟨z, hz.1, hp⟩

end ZilberPink.Coordinates.Variation
