import ZilberPink.MixedImageFinite

/-!
# Selecting compact analytic patches from lifts of convergent ultrafilters
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open ComplexGerms Module
variable {n k : ℕ} {x : Vec n} {S : Set (Vec n)}

namespace ImagePatch

def Charted (S : Set (Vec n)) (x : Vec n) (k : ℕ) : Prop :=
  ∀ F : Ultrafilter (Vec n), (F : Filter _) ≤ 𝓝 x → S ∈ F →
    ∃ P : ImagePatch n, P.rank ≤ k ∧ P.region ⊆ closure S ∧ P.core ∈ F

theorem Charted.presents (h : Charted S x k) :
    ∃ B : Set (ImagePatch n), Presents B S x k := by
  let I := {P : ImagePatch n // P.rank ≤ k ∧ P.region ⊆ closure S}
  obtain ⟨J,hj⟩ := finite_cover_of_ultra (𝓝[S] x) (fun i : I => i.val.core) (by
    intro F hF
    obtain ⟨P,hp,hr,hc⟩ := h F (hF.trans nhdsWithin_le_nhds) (hF self_mem_nhdsWithin)
    exact ⟨⟨P,hp,hr⟩,hc⟩)
  refine ⟨Subtype.val '' (J : Set I),J.finite_toSet.image _,?_,?_,?_⟩
  · rintro _ ⟨i,_,rfl⟩; exact i.2.1
  · intro y hy
    obtain ⟨_,⟨i,_,rfl⟩,he⟩ := mem_iUnion₂.mp hy
    exact i.2.2 he
  filter_upwards [eventually_nhdsWithin_iff.mp hj] with y hy hs
  obtain ⟨i,hi,hh⟩ := hy hs
  exact mem_iUnion₂.mpr ⟨i.val,⟨i,hi,rfl⟩,hh⟩

end ImagePatch
end
end ZilberPink.Coordinates
