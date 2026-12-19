import ZilberPink.MixedImageLeading
import ZilberPink.MixedImageUltra

/-!
# A compact presentation in pure dimension from a dense family of full-dimensional branches
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open ComplexGerms Module
variable {n k : ℕ} {x : Vec n} {S : Set (Vec n)}

namespace ImagePatch
variable {B : Set (ImagePatch n)} {T : Set (Vec n)}

theorem Presents.cover_pure (h : Presents B S x k)
    (hfull : ∀ y ∈ S, ∃ P : ImagePatch n, P.rank = k ∧ P.region ⊆ closure S ∧ y ∈ P.region) :
    ∀ᶠ y in 𝓝 x, y ∈ closure S → y ∈ cores (top B k) := by
  have hf : (top B k).Finite := h.finite.subset fun _ hp => hp.1
  have hg : (lower B k).Finite := h.finite.subset fun _ hp => hp.1
  apply (show Presents (top B k) S x k from ⟨hf,fun _ hp => hp.2.le,h.high_maps,?_⟩).covers_closure
  filter_upwards [h.covers_closure.eventually_nhds] with y hy hz
  obtain ⟨P,hp,hm,t,ht,rfl⟩ := hfull y hz
  have hu := (P.F.analytic t ht).continuousAt.tendsto
  have hv := P.avoids (lower B k) hg.countable (fun Q hq => hq.2.trans_le hp.ge) ht
  refine (compact_cores _ hf).isClosed.mem_of_frequently_of_tendsto ?_ hu
  refine (hv.and_eventually ((hu.eventually hy).and (P.F.isOpen.eventually_mem ht))).mono ?_
  rintro u ⟨hn,he,hu'⟩
  exact (h.split (he (hm ⟨u,hu',rfl⟩))).resolve_right (fun h' => hn (cores_sub _ h'))

theorem rank_le_of_near {P Q : ImagePatch n} {u : Vec P.F.d} (hu : u ∈ P.F.U)
    (hm : ∀ᶠ v in 𝓝 u, P.F.f v ∈ Q.region) : P.rank ≤ Q.rank := by
  by_contra! h
  have ht := P.avoids {Q} (countable_singleton _) (by rintro _ rfl; exact h) hu
  obtain ⟨v,hv,he⟩ := (ht.and_eventually hm).exists
  exact hv (mem_iUnion₂.mpr ⟨Q,rfl,he⟩)

end ImagePatch
end
end ZilberPink.Coordinates
