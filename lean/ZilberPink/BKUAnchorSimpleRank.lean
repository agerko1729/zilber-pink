import ZilberPink.BKUAnchorMonodromy
import ZilberPink.TRGenericGroup

/-!
# A rational subgroup with a full-dimensional Hodge orbit

Inside the generic group, a rational subgroup containing the central
Hodge torus and having full filtered rank is the whole generic group.
Indeed it contains all the lowering gauges near the center.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Set
open scoped Topology
noncomputable section

variable {B : ModelObj} {r : ℕ} (V : Variation B.M r)

theorem genericGroup_eq_of_full_orbit {z : B.X} {G : Set (Mat r)} (hG : RationalGroup G)
    (hle : G ⊆ V.genericGroup z) (ht : hodgeTorus V.weight V.label (V.H z z) ⊆ G)
    (hr : V.data.a (whole B.X) ≤ Filtered.rank (parabolicSpace V.label (V.H z z)) (lieSpace hG)) :
    V.genericGroup z = G := by
  let H := V.rational_genericGroup B.smooth z
  have hz := V.polarized z z (V.covers z)
  obtain ⟨k,q,hk,hq⟩ := exists_lower_equations hG H hle hz.basis ht
  rw [V.domain_eq_generic_rank z] at hr
  have hk' : k = 0 := by omega
  subst k
  refine Subset.antisymm (V.genericGroup_subset_of_germ B.smooth ?_) hle
  obtain ⟨P⟩ := B.smooth.2.exists_local_plot z
  have hp : P.g 0 ∈ V.patch z := P.center.symm ▸ V.covers z
  have hn := (V.exists_genericGroup_near B.smooth (V.openPatch z z (V.covers z))).1
  have hn' : B.M.Near (P.g 0) (fun t => t ∈ V.patch z ∧ V.markedGroup z t ⊆ V.genericGroup z) := by
    rw [P.center]
    unfold GroupGerm at hn
    exact hn.mono fun t h => h (mem_univ t)
  have hg := P.plot.eventually_of_near hn'
  obtain ⟨R,_,_,he⟩ := V.exists_plot_gauge P.plot hp H
    (hg.mono fun _ h => (torus_le_pointGroup _ _ _).trans h.2)
  rw [P.center] at he
  apply P.near_of_eventually
  filter_upwards [he,hg] with t he hg _
  obtain ⟨hd,hl,hm,hstep⟩ := he
  have h₁ := (H.lower_grade_mem_iff hz (ht.trans hle) hd hl).mpr hm
  have h₂ := (hq _ h₁ (fun _ _ h => lower_grade_entry V.weight hz.basis hd hl h)).mp
    (Subsingleton.elim _ _)
  obtain ⟨A,ha,hA⟩ := (hG.lower_gauge_mem_iff_orbit hz ht hd hl).mp
    ((hG.lower_grade_mem_iff hz ht hd hl).mp h₂)
  exact ⟨hg.1,pointGroup_le_of_flag_orbit hG hz (V.polarized _ _ hg.1) ht ha
    (fun p => (columnSpace_mul _ _ _).symm.trans ((hA p).symm.trans (hstep p).symm))⟩

theorem genericGroup_normalizes_piece_of_envelope (hb : B.M.StableOverAlgebraics)
    {Y : Subvariety B.X} (y : (AnchorSpread.piece B Y).B.X)
    (he : V.data.a (hb.envelope Y) = V.data.a (whole B.X)) :
    V.genericGroup ((AnchorSpread.piece B Y).val y) ⊆
      normalizer (lieSpace ((V.pullback (AnchorSpread.piece B Y).regular).rational_algebraicMonodromy y)) := by
  obtain ⟨G,hG,hle,hn,ht,hr⟩ := V.exists_envelope_normalizing_group hb y
  rw [V.genericGroup_eq_of_full_orbit hG hle ht (he.symm.le.trans hr)]
  exact hn

end
end ZilberPink.Coordinates.Variation
