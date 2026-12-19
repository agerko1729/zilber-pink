import ZilberPink.MixedImageFamily

/-!
# Ultrafilter characterization of a finite local cover
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

theorem finite_cover_of_ultra {α ι : Type} (L : Filter α) (D : ι → Set α)
    (h : ∀ F : Ultrafilter α, (F : Filter α) ≤ L → ∃ i, D i ∈ F) :
    ∃ J : Finset ι, ∀ᶠ x in L, ∃ i ∈ J, x ∈ D i := by
  classical
  by_contra! hn
  let E (s : Finset ι) := {x | ∀ i ∈ s, x ∉ D i}
  have hd : Directed (· ≥ ·) E := fun u v =>
    ⟨u ∪ v,fun _ h i hi => h i (Finset.mem_union_left v hi),fun _ h i hi => h i (Finset.mem_union_right u hi)⟩
  let G := ⨅ s, 𝓟 (E s)
  haveI : (G ⊓ L).NeBot := (hasBasis_iInf_principal hd).inf_neBot_iff.mpr (by
    intro i _ T ht
    exact ((hn i).and_eventually ht).exists)
  let F := Ultrafilter.of (G ⊓ L)
  have hf : (F : Filter α) ≤ G ⊓ L := Ultrafilter.of_le _
  obtain ⟨i,hi⟩ := h F (hf.trans inf_le_right)
  have hr : E {i} ∈ (F : Filter α) :=
    le_principal_iff.mp ((hf.trans inf_le_left).trans (iInf_le (fun s => 𝓟 (E s)) {i}))
  obtain ⟨x,h₁,h₂⟩ := Filter.nonempty_of_mem (inter_mem hi hr)
  exact h₂ i (Finset.mem_singleton_self _) h₁
end
end ZilberPink.Coordinates
