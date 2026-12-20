import ZilberPink.NeatTranslateBounds
import ZilberPink.NeatTranslateInverse
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Properness on the punctured scalar line
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

namespace NeatMarker

open Metric

def mapJ (x : valid) := J x.val

theorem continuous_mapJ : Continuous mapJ := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  exact ((Translates.diff x.property.1 x.property.2).1.comp (diff x.property).1).continuousAt.comp
    continuous_subtype_val.continuousAt

private def graph := {p : ℂ × ℂ | p.2 * bot p.1 = top p.1}

private theorem graphEq (x y : ℂ) : (x,y) ∈ graph ↔ ∃ h : x ∈ valid, mapJ ⟨x,h⟩ = y := by
  exact (graph_iff x y).trans ⟨fun ⟨h,e⟩ => ⟨h,e.symm⟩,fun ⟨h,e⟩ => ⟨h,e.symm⟩⟩

theorem proper_J : IsProperMap (mapJ) := by
  refine isProperMap_iff_isCompact_preimage.mpr ⟨continuous_mapJ,?_⟩
  intro K hK
  obtain ⟨R,hR⟩ := hK.exists_bound_of_continuousOn continuous_id.continuousOn
  let S := graph ∩ Prod.snd ⁻¹' K
  have hc : IsCompact S := by
    refine ((isCompact_closedBall (0 : ℂ) (24+4*R)).prod hK).of_isClosed_subset
      ((show IsClosed graph from closed_graph).inter (hK.isClosed.preimage continuous_snd)) ?_
    rintro ⟨v,w⟩ ⟨hg,hw⟩
    obtain ⟨hv,he⟩ := (graphEq v w).mp hg
    refine ⟨?_,hw⟩
    rw [mem_closedBall,dist_zero_right]
    have h : ‖v‖ ≤ 24+4*‖mapJ ⟨v,hv⟩‖ := norm_le hv
    rw [he] at h
    have hr : ‖w‖ ≤ R := hR w hw
    linarith only [h,hr]
  rw [Subtype.isCompact_iff]
  have he : Subtype.val '' (mapJ ⁻¹' K) = Prod.fst '' S := by
    ext v
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨(u.val,mapJ u),⟨(graphEq _ _).mpr ⟨u.property,rfl⟩,hu⟩,rfl⟩
    rintro ⟨⟨w,t⟩,⟨hg,ht⟩,rfl⟩
    obtain ⟨hw,he⟩ := (graphEq w t).mp hg
    exact ⟨⟨w,hw⟩,show mapJ ⟨w,hw⟩ ∈ K from he.symm ▸ (show t ∈ K from ht),rfl⟩
  rw [he]
  exact hc.image continuous_fst

end NeatMarker
end
end ZilberPink.Legendre
