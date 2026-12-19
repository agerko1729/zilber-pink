import ZilberPink.MixedImageLeading
import ZilberPink.MixedImageOutside

/-!
# The remaining compact charts have smaller rank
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

theorem residual {m : ℕ} (hk : k = m+1) :
    Charted (closure S \ regions (top B k)) x m := by
  intro F hF hR
  let L := lower B k
  let T := regions (top B k)
  have hL : L.Finite := h.finite.subset fun _ hp => hp.1
  letI := hL.to_subtype
  have hu : ∀ᶠ y in (F : Filter _), ∃ P : L, y ∈ P.val.core := by
    filter_upwards [hR,hF h.covers_closure] with y hy he
    have hl := (h.split (he hy.1)).resolve_left (fun h' => hy.2 (cores_sub _ h'))
    obtain ⟨P,hp,hh⟩ := mem_iUnion₂.mp hl
    exact ⟨⟨P,hp⟩,hh⟩
  obtain ⟨⟨P,hp,hlt⟩,hp'⟩ := Ultrafilter.eventually_exists_iff.mp hu
  obtain ⟨t,ht,he,hm⟩ := P.lift hF hp'
  have ht' : ∃ᶠ u in 𝓝 t, P.F.f u ∉ T := by
    apply not_eventually.mp
    intro hh
    have hw : T ∈ (F : Filter _) := hm hh
    obtain ⟨_,ha,hb⟩ := Filter.nonempty_of_mem (inter_mem hR hw)
    exact ha.2 hb
  have hva : P.region ⊆ closure S := fun _ he' => h.maps (mem_iUnion₂.mpr ⟨P,hp,he'⟩)
  have hv := P.outside ht hva (he.symm ▸ h.zeros_high) ht'
  obtain ⟨Q,hq,hr,hc⟩ := P.refine_at ht hm hv
  exact ⟨Q,by omega,hr,hc⟩

end ImagePatch.Presents
end
end ZilberPink.Coordinates
