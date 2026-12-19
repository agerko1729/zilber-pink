import ZilberPink.MixedImageHighest

/-!
# Equations for the largest dimensional part of a compactly covered germ
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open ComplexGerms Module
variable {n k : ℕ} {x : Vec n} {S : Set (Vec n)}

namespace ImagePatch.Presents
variable {B : Set (ImagePatch n)} (h : Presents B S x k)
include h

theorem zeros_high : ZerosAt (regions (top B k)) x := by
  have hf : (top B k).Finite := h.finite.subset fun _ hp => hp.1
  by_cases hx : x ∈ regions (top B k)
  · let I := ↥(top B k)
    let F := fun i : I => i.val.asRank i.property.2
    have hm (i : I) : MapsTo (F i).f (F i).U (regions (top B k)) :=
      fun t ht => mem_iUnion₂.mpr ⟨i.val,i.property,t,ht,rfl⟩
    have he (i : I) (t : Vec (F i).d) (ht : t ∈ (F i).U) :
        ∃ᶠ u in 𝓝 t, finrank ℂ (fderiv ℂ (F i).f u).toLinearMap.range = k :=
      (i.val.full t ht).mono fun _ hu => hu.trans i.property.2
    let P : CompactImagePresentation (regions (top B k)) x k :=
      ⟨I,hf.to_subtype,F,fun i => i.val.K,fun i => i.val.compact,fun i => i.val.subset,
        hm,h.cover_high.mono (by
          intro y hy hz
          obtain ⟨Q,hq,ht⟩ := mem_iUnion₂.mp (hy hz)
          exact ⟨⟨Q,hq⟩,ht⟩),he⟩
    exact P.zerosAt hx
  apply ZerosAt.empty.congr
  have hn : x ∉ cores (top B k) := fun hz => hx (cores_sub _ hz)
  filter_upwards [h.cover_high,(compact_cores _ hf).isClosed.isOpen_compl.eventually_mem hn] with t ht hw
  exact iff_of_false (notMem_empty _) (fun he => hw (ht he))

end ImagePatch.Presents
end
end ZilberPink.Coordinates
