import ZilberPink.MixedImagePure

/-!
# Choosing the full-dimensional parameters at a closure point
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open ComplexGerms Module
variable {n k : ℕ} {x : Vec n} {S : Set (Vec n)}

namespace ImagePatch
variable {T : Set (Vec n)}

theorem pure_of_lifts (ht : T ⊆ closure S)
    (hf : ∀ y ∈ S, ∃ P : ImagePatch n, P.rank = k ∧ P.region ⊆ closure S ∧ y ∈ P.region)
    (hp : ∀ F : Ultrafilter (Vec n), (F : Filter _) ≤ 𝓝 x → S ∈ F →
      ∃ P : ImagePatch n, P.rank ≤ k ∧ P.region ⊆ T ∧ P.core ∈ F) :
    Nonempty (CompactImagePresentation T x k) := by
  let I := {P : ImagePatch n // P.rank ≤ k ∧ P.region ⊆ T}
  obtain ⟨J,hj⟩ := finite_cover_of_ultra (𝓝[S] x) (fun i : I => i.val.core) (by
    intro F hF
    obtain ⟨P,hr,hg,hc⟩ := hp F (hF.trans nhdsWithin_le_nhds) (hF self_mem_nhdsWithin)
    exact ⟨⟨P,hr,hg⟩,hc⟩)
  let B := Subtype.val '' (J : Set I)
  have hb : B.Finite := J.finite_toSet.image _
  have hm (P) (h : P ∈ B) : P.rank ≤ k ∧ P.region ⊆ T := by
    obtain ⟨i,_,rfl⟩ := h; exact i.property
  have hh : Presents B S x k := by
    refine ⟨hb,fun P h => (hm P h).1,?_,?_⟩
    · intro y hy
      obtain ⟨P,h,he⟩ := mem_iUnion₂.mp hy
      exact ht ((hm P h).2 he)
    filter_upwards [eventually_nhdsWithin_iff.mp hj] with y hy hs
    obtain ⟨i,hi,he⟩ := hy hs
    exact mem_iUnion₂.mpr ⟨i.val,⟨i,hi,rfl⟩,he⟩
  let U := top B k
  have hU : U.Finite := hb.subset fun _ h => h.1
  let F := fun i : U => i.val.asRank i.property.2
  refine ⟨⟨↥U,hU.to_subtype,F,fun i => i.val.K,fun i => i.val.compact,fun i => i.val.subset,
    fun i v hv => (hm i.1 i.2.1).2 ⟨v,hv,rfl⟩,?_,fun i u hu => (i.val.full u hu).mono fun _ h => h.trans i.2.2⟩⟩
  filter_upwards [hh.cover_pure hf] with y hy hv
  obtain ⟨P,hp,he⟩ := mem_iUnion₂.mp (hy (ht hv))
  exact ⟨⟨P,hp⟩,he⟩

end ImagePatch
end
end ZilberPink.Coordinates
