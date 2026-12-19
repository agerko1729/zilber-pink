import ZilberPink.MixedImageFamily

/-!
# Local compactness of the images of maximal rank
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

theorem cover_high : ∀ᶠ y in 𝓝 x, y ∈ regions (top B k) → y ∈ cores (top B k) := by
  have hf : (top B k).Finite := h.finite.subset fun _ hp => hp.1
  have hg : (lower B k).Finite := h.finite.subset fun _ hp => hp.1
  filter_upwards [h.covers_closure.eventually_nhds] with y hy hz
  obtain ⟨P,hp,t,ht,rfl⟩ := mem_iUnion₂.mp hz
  have hu : Tendsto P.F.f (𝓝 t) (𝓝 (P.F.f t)) := (P.F.analytic t ht).continuousAt
  have hv := P.avoids (lower B k) hg.countable (fun Q hq => hq.2.trans_le hp.2.ge) ht
  refine (compact_cores _ hf).isClosed.mem_of_frequently_of_tendsto ?_ hu
  refine (hv.and_eventually ((hu.eventually hy).and (P.F.isOpen.eventually_mem ht))).mono ?_
  rintro u ⟨hn,he,hu'⟩
  have hh := he (h.high_maps (mem_iUnion₂.mpr ⟨P,hp,u,hu',rfl⟩))
  exact (h.split hh).resolve_right (fun h' => hn (cores_sub _ h'))

end ImagePatch.Presents
end
end ZilberPink.Coordinates
