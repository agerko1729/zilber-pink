import ZilberPink.ZOGermGroup
import ZilberPink.GenericDomain
import ZilberPink.ArithmeticFlagBound

/-!
# Generic reference flags close to a sample

At a parametrized sample the marked germ group is attained
arbitrarily nearby. The sample can have a strictly smaller
group, but its flag lies in the same real orbit for the
generic group.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Set
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r d : ℕ}
  {M : ProjectiveModel X n} (V : Variation M r) {i x : X} {Y : Subvariety X}

theorem near_real_orbit_of_subset (hs : M.Smooth) (hi : x ∈ V.patch i)
    {G : Set (Mat r)} (hG : RationalGroup G) (hx : V.markedGroup i x ⊆ G) :
    M.Near x (fun y => V.markedGroup i y ⊆ G →
      V.H i y ∈ orbitFrames V.label (realIdentityGroup G) (V.H i x)) := by
  obtain ⟨P⟩ := hs.2.exists_local_plot x
  have hp : P.g 0 ∈ V.patch i := P.center.symm ▸ hi
  have hpatch := P.plot.eventually_of_near (V.openPatch _ _ hp)
  obtain ⟨S,hS⟩ := V.transversality _ _ P.g P.plot hpatch
  have ht : ContinuousAt S 0 := continuousAt_pi.mpr fun k =>
    continuousAt_pi.mpr fun l => (hS.analytic k l).continuousAt
  have h₀ := hS.flags.self_of_nhds
  have he : ∀ p, step V.label (S 0) p = step V.label (V.H i x) p := by
    simpa only [Function.comp_apply,P.center] using h₀.2
  have hr := hG.eventually_real_orbit_of_containment (V.polarized i x hi)
    ((torus_le_pointGroup _ _ _).trans hx) h₀.1 he
  apply P.near_of_eventually
  filter_upwards [hpatch,hS.flags,ht.tendsto.eventually hr] with t hi hf hr hsub
  have hb := V.polarized i _ hi
  obtain ⟨_,T,hT,he⟩ := hr ⟨_,hb,hf.2,(torus_le_pointGroup _ _ _).trans hsub⟩
  exact ⟨hb.basis,T,hT,fun p => (hf.2 p).symm.trans (he p)⟩

theorem exists_reference_near (hs : M.Smooth) (P : M.LocalPlot (Y : Set X) x d)
    (hi : x ∈ V.patch i) {N : X → Prop} (hN : M.Near x N) :
    ∃ y ∈ (Y : Set X), ∃ hy : y ∈ V.patch i, N y ∧ V.dimPointLie y = V.data.g Y ∧
      V.germGroup Y i x = V.markedGroup i y ∧
      Filtered.rank (parabolicSpace V.label (V.H i y)) (V.chartLieSpace hy) = V.data.a Y ∧
      V.H i x ∈ orbitFrames V.label (realIdentityGroup (V.markedGroup i y)) (V.H i y) := by
  have hx := P.center ▸ P.lands.self_of_nhds
  obtain ⟨z,_,hz,he,hg,hd,_⟩ := V.germGroup_maximal hs P hi
  have hG := V.markedGroup_rational hz
  have hr := V.near_real_orbit_of_subset hs hi hG (hg.self hx).2
  obtain ⟨y,hy,⟨hyN,hyG,hyR⟩,hym,hyr⟩ := V.exists_maxima_near hs hx (hN.and (hg.and hr))
  obtain ⟨hiy,hle⟩ := hyG hy
  have hm : V.chartLieSpace hiy = V.chartLieSpace hz :=
    Submodule.eq_of_le_of_finrank_eq (lieSpace_mono _ _ hle)
      ((V.chart_finrank hiy).symm.trans (hym.trans (hd.symm.trans (V.chart_finrank hz))))
  have heq : V.markedGroup i z = V.markedGroup i y :=
    Subset.antisymm ((V.markedGroup_rational hiy).pointGroup_subset_of_lie (V.polarized i z hz).basis hm.ge) hle
  refine ⟨y,hy,hiy,hyN,hym,he.trans heq,(V.chart_orbitRank hiy).symm.trans hyr,?_⟩
  rw [← heq]
  exact hG.mem_real_orbit_symm (V.polarized i x hi).basis (hyR hle)

end ZilberPink.Coordinates.Variation
