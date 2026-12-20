import ZilberPink.LowFamilySegments

/-!
# Category bound for a family of analytic images of small dimension
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace LowerDimension

variable {d k n q : ℕ}

theorem Small.countable {A : Set (Vec q)} (h : Small d A) (hd : d ≤ 1) : A.Countable := by
  induction h with
  | @image k U g hk _ =>
    have he : k = 0 := by omega
    subst k
    exact (to_countable U).image g
  | subset _ hs ih => exact ih.mono hs
  | union _ ih => exact countable_iUnion ih

theorem Small.meagre_preimage {X : Type} [TopologicalSpace X] {f : X → Vec q} (hf : Continuous f)
    (hn : ∀ S, Small d S → Dense (f ⁻¹' S)ᶜ) {A : Set (Vec q)} (h : Small d A) : IsMeagre (f ⁻¹' A) := by
  induction h with
  | @image k U g hk hg =>
    have hm (x) (hx : x ∈ U) : ∃ T ∈ 𝓝 x, IsMeagre (f ⁻¹' (g '' T)) := by
      obtain ⟨r,hr,ha⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hg x hx).eventually_analyticAt
      let T := Metric.closedBall x r
      have ht : AnalyticOnNhd ℂ g T := fun _ h => ha h
      refine ⟨T,Metric.closedBall_mem_nhds _ hr,IsNowhereDense.isMeagre ?_⟩
      have hc := ((isCompact_closedBall x r).image_of_continuousOn ht.continuousOn).isClosed.preimage hf
      rw [IsNowhereDense,hc.closure_eq]
      exact interior_eq_empty_iff_dense_compl.mpr (hn _ (.image hk ht))
    choose T ht hm using hm
    obtain ⟨B,hB,he⟩ := (HereditarilyLindelofSpace.isLindelof U).elim_nhds_subcover' T ht
    haveI : Countable B := hB.to_subtype
    apply (isMeagre_iUnion (fun x : B => hm x.val.val x.val.property)).mono
    rintro z ⟨y,hy,hz⟩
    obtain ⟨x,hx,hv⟩ := mem_iUnion₂.mp (he hy)
    exact mem_iUnion_of_mem (⟨x,hx⟩ : B) ⟨y,hv,hz⟩
  | subset _ hs ih => exact ih.mono (preimage_mono hs)
  | union _ ih => rw [preimage_iUnion];exact isMeagre_iUnion ih

end LowerDimension
end
end ZilberPink.Coordinates
