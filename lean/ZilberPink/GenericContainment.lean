import ZilberPink.AnalyticTransport
import ZilberPink.CompactCurve
import ZilberPink.LieInclusion
import ZilberPink.TransportChart

/-!
# Generic point groups up to integral isometry

A point attaining the maximum Lie dimension has the largest group
on a small marked plot through the point. The transported locus
is analytic on plots. Inclusion of a germ therefore propagates
over an analytic cover of the larger subvariety. For a nested
pair, equality of the dimension labels is equivalent to equality
of the generic point groups under an integral isometry.
-/

namespace ZilberPink.Coordinates

open Set Filter Module
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n r d : ℕ} {M : ProjectiveModel X n}

/-- One germ in one chart suffices for inclusion in a set analytic on plots. -/
theorem ConnectedPlotCover.subset_of_analytic_germ {S A : Set X}
    (C : ConnectedPlotCover S) (ha : C.Analytic M) (hA : M.PlotAnalyticSet A)
    {i : C.index} {u : Vec (C.chart i).d} (hu : u ∈ (C.chart i).U)
    (hg : ∀ᶠ t in 𝓝 u, (C.chart i).f t ∈ A) : S ⊆ A := by
  let good := fun j => MapsTo (C.chart j).f (C.chart j).U A
  have hi : good i := hA.continue_on (ha i).2.1.isPreconnected (ha i).2.2 hu hg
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

namespace RationalChange

variable (e : RationalChange r) {G H : Set (Mat r)}

private theorem finrank_le_of_maps (hG : RationalGroup G) (hH : RationalGroup H)
    (h : MapsTo e.act G H) : finrank ℂ (lieSpace hG) ≤ finrank ℂ (lieSpace hH) := by
  rw [← groupRank_eq_finrank, ← groupRank_eq_finrank]
  exact maxRank_mono (fun _ hk => e.independentMod_map (e.maps_lie h)
    (by rintro _ rfl; simp [act]) hk)

/-- In a point group, a rational subgroup of the same Lie dimension
is the whole group. The source may be in a different marking. -/
theorem image_eq_iff_finrank_eq {w : ℤ} {a : Fin r → ℤ} {B : Mat r}
    (hG : RationalGroup G) (hB : B.det ≠ 0) (h : e.act '' G ⊆ pointGroup w a B) :
    e.act '' G = pointGroup w a B ↔
      finrank ℂ (lieSpace hG) = finrank ℂ (lieSpace (rational_pointGroup w a B hB)) := by
  have he : e.act '' G = e.reverse.act ⁻¹' G := by
    ext T
    constructor
    · rintro ⟨U, hu, rfl⟩
      simpa only [mem_preimage, reverse_act] using hu
    · exact fun ht => ⟨_, ht, e.act_reverse T⟩
  have hI : RationalGroup (e.act '' G) := he.symm ▸ e.reverse.rational_preimage hG
  have hH := rational_pointGroup w a B hB
  constructor
  · intro heq
    apply le_antisymm (e.finrank_le_of_maps hG hH (image_subset_iff.mp h))
    apply e.reverse.finrank_le_of_maps hH hG
    intro T ht
    rw [← heq, he] at ht
    exact ht
  · intro hd
    have hle := lieSpace_mono hI hH h
    have hr : finrank ℂ (lieSpace hH) ≤ finrank ℂ (lieSpace hI) := by
      rw [← hd]
      exact e.finrank_le_of_maps hG hI (fun _ ht => ⟨_, ht, rfl⟩)
    have heq := Submodule.eq_of_le_of_finrank_eq hle (le_antisymm (Submodule.finrank_mono hle) hr)
    exact Subset.antisymm h (hI.pointGroup_subset_of_lie hB heq.ge)

end RationalChange

namespace Variation

variable [IrreducibleSpace X] (V : Variation M r) {Z Y : Subvariety X} {i j x y : X}

/-- At a point attaining the group maximum, every plot in the
subvariety has its nearby groups contained in the central group. -/
theorem eventually_markedGroup_subset {f : Vec d → X} (hf : M.Plot f)
    (hY : ∀ᶠ t in 𝓝 (0 : Vec d), f t ∈ (Y : Set X)) (hi : f 0 ∈ V.patch i)
    (hmax : V.dimPointLie (f 0) = V.data.g Y) :
    ∀ᶠ t in 𝓝 (0 : Vec d), f t ∈ V.patch i ∧ V.markedGroup i (f t) ⊆ V.markedGroup i (f 0) := by
  obtain ⟨ε, he, hp, ha⟩ := V.exists_ball_torusOperator hf hi
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp (hY.and (Metric.ball_mem_nhds _ he))
  let U := Metric.ball (0 : Vec d) δ
  have h₀ : (0 : Vec d) ∈ U := Metric.mem_ball_self hδ
  have hpatch (t) (ht : t ∈ U) : f t ∈ V.patch i := hp _ (hsub ht).2
  let H := V.H i ∘ f
  have hb (t) (ht : t ∈ U) : (H t).det ≠ 0 := (V.polarized i _ (hpatch t ht)).basis
  have ht : AnalyticTorus V.weight V.label H U := fun z _ l j t hm => ha z l j t (hsub hm).2
  letI : Nonempty U := ⟨⟨0, h₀⟩⟩
  obtain ⟨v, hv⟩ :=
    (dense_largest_pointGroup Metric.isOpen_ball (Metric.isConnected_ball hδ).isPreconnected hb ht).nonempty
  have hle := hv 0 h₀
  have hL : V.chartLieSpace hi ≤ V.chartLieSpace (hpatch _ v.property) := lieSpace_mono _ _ hle
  have hd : V.dimPointLie (f v) ≤ V.data.g Y :=
    (V.group_isGreatest Y).2 ⟨f v, (hsub v.property).1, rfl⟩
  have heq : finrank ℂ (V.chartLieSpace hi) = finrank ℂ (V.chartLieSpace (hpatch _ v.property)) := by
    apply le_antisymm (Submodule.finrank_mono hL)
    rw [← V.chart_finrank, ← V.chart_finrank]
    exact hd.trans_eq hmax.symm
  have hG := pointGroup_eq_of_finrank_eq (hb 0 h₀) (hb v v.property) hle heq
  filter_upwards [Metric.ball_mem_nhds (0 : Vec d) hδ] with t hu
  exact ⟨hpatch t hu, (hv t hu).trans hG.ge⟩

/-- Only the subvariety needs an analytic cover. No Zariski closedness
of the transported locus is required. -/
theorem subset_transported_of_max (hc : AnalyticCover M (Y : Set X))
    (hy : y ∈ (Y : Set X)) (hi : y ∈ V.patch i) (hm : V.dimPointLie y = V.data.g Y) :
    (Y : Set X) ⊆ V.transported i (V.markedGroup i y) := by
  obtain ⟨C, ha⟩ := hc
  obtain ⟨l, u, hu, rfl⟩ := C.covers hy
  apply C.subset_of_analytic_germ ha (V.analytic_transported hi) hu
  let f := fun v => (C.chart l).f (u + v)
  have hf : M.Plot f := (ha l).2.2 u hu
  have h₀ : f 0 = (C.chart l).f u := by simp [f]
  have hY : ∀ᶠ v in 𝓝 (0 : Vec (C.chart l).d), f v ∈ (Y : Set X) := by
    have ht : Tendsto (fun v => u + v) (𝓝 0) (𝓝 u) := by
      simpa using (continuous_const.add continuous_id :
        Continuous (fun v : Vec (C.chart l).d => u + v)).tendsto 0
    exact (ht.eventually ((ha l).1.mem_nhds hu)).mono fun _ hv => C.lands l hv
  have hm' := V.eventually_markedGroup_subset hf hY (h₀.symm ▸ hi) (h₀.symm ▸ hm)
  have hg := hm'.mono fun _ h => V.mem_transported h.1 h.2
  have ht : Tendsto (fun v => v - u) (𝓝 u) (𝓝 0) := by
    simpa using (continuous_id.sub continuous_const :
      Continuous (fun v : Vec (C.chart l).d => v - u)).tendsto u
  simpa [f] using ht.eventually hg

/-- Under any rational change giving inclusion of maximal point groups,
equality is detected by the group labels. -/
theorem image_eq_iff_label_eq (hj : x ∈ V.patch j) (hi : y ∈ V.patch i)
    (hZ : V.dimPointLie x = V.data.g Z) (hY : V.dimPointLie y = V.data.g Y)
    (e : RationalChange r) (he : e.act '' V.markedGroup j x ⊆ V.markedGroup i y) :
    e.act '' V.markedGroup j x = V.markedGroup i y ↔ V.data.g Z = V.data.g Y := by
  have h := e.image_eq_iff_finrank_eq (V.markedGroup_rational hj) (V.polarized i y hi).basis he
  change _ ↔ finrank ℂ (V.chartLieSpace hj) = finrank ℂ (V.chartLieSpace hi) at h
  rw [← V.chart_finrank, ← V.chart_finrank] at h
  rw [← hZ, ← hY]
  exact h

/-- Generic inclusion up to integral isometry at arbitrary points of
maximal group dimension, in any markings at those points. Only the
larger subvariety needs an analytic cover. -/
theorem generic_containment (hc : AnalyticCover M (Y : Set X)) (hle : Z ≤ Y)
    (hx : x ∈ (Z : Set X)) (hy : y ∈ (Y : Set X)) (hj : x ∈ V.patch j) (hi : y ∈ V.patch i)
    (hZ : V.dimPointLie x = V.data.g Z) (hY : V.dimPointLie y = V.data.g Y) :
    ∃ e : RationalChange r, e.integral ∧
      (∀ v u, pairing (V.Q i) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q j) v u) ∧
      e.act '' V.markedGroup j x ⊆ V.markedGroup i y ∧
      (e.act '' V.markedGroup j x = V.markedGroup i y ↔ V.data.g Z = V.data.g Y) := by
  have h := V.subset_transported_of_max hc hy hi hY (hle hx)
  obtain ⟨e, he, hq, hm⟩ := (V.mem_transported_iff hj).mp h
  have hg : e.act '' V.markedGroup j x ⊆ V.markedGroup i y := image_subset_iff.mpr hm
  exact ⟨e, he, hq, hg, V.image_eq_iff_label_eq hj hi hZ hY e hg⟩

/-- For nested subvarieties the dimension-label test is equivalent to
conjugacy of their maximal point groups by an integral isometry. -/
theorem label_eq_iff_integral_conjugacy (hc : AnalyticCover M (Y : Set X)) (hle : Z ≤ Y)
    (hx : x ∈ (Z : Set X)) (hy : y ∈ (Y : Set X)) (hj : x ∈ V.patch j) (hi : y ∈ V.patch i)
    (hZ : V.dimPointLie x = V.data.g Z) (hY : V.dimPointLie y = V.data.g Y) :
    V.data.g Z = V.data.g Y ↔ ∃ e : RationalChange r, e.integral ∧
      (∀ v u, pairing (V.Q i) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q j) v u) ∧
      e.act '' V.markedGroup j x = V.markedGroup i y := by
  constructor
  · intro h
    obtain ⟨e, he, hq, _, hg⟩ := V.generic_containment hc hle hx hy hj hi hZ hY
    exact ⟨e, he, hq, hg.mpr h⟩
  · rintro ⟨e, _, _, hg⟩
    exact (V.image_eq_iff_label_eq hj hi hZ hY e hg.le).mp hg

end Variation
end ZilberPink.Coordinates
