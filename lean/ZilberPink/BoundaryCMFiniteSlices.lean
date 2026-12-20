import ZilberPink.BoundaryCMNarrow

/-!
# Reducing countably many boundary values to finitely many
-/

namespace ZilberPink.Legendre.RealCM.Boundary

open Function Set Filter
open scoped Topology
noncomputable section

open CuspBalance Coordinates
variable {k : ℕ}

open Factors ModelObj TriangleCusp AffineLine
variable {Y : Subvariety (power k).X}

variable {A : Set (Vec k)} {C : Set ℂ}

private theorem narrow_cover (h : Narrow A C) (hc : C.Countable) (s : Finset (Fin k))
    (j : Fin k) (F : Finset (Fin k)) :
    ∃ T : Finset (Fin k × ℂ), (∀ t ∈ T, t.1 ∈ F ∧ (t.1 ∈ s → t.2 ≠ 0)) ∧
      (j ∈ s → 2 < F.card → ∀ y ∈ hull (chart s A), y j = 0 → ∃ t ∈ T, y t.1 = t.2) := by
  classical
  by_cases hj : j ∈ s ∧ 2 < F.card
  swap
  · exact ⟨∅,by simp,fun hi hh => (hj ⟨hi,hh⟩).elim⟩
  let R := {t : Fin k × ℂ | t.1 ∈ F ∧ (t.1 ∈ s → t.2 ≠ 0) ∧ t.2 ∈ C ∪ Inv.inv '' C}
  have hr : R ⊆ (univ : Set (Fin k)) ×ˢ (C ∪ Inv.inv '' C) := fun _ ht => ⟨mem_univ _,ht.2.2⟩
  have hs : R.Countable := ((Set.to_countable (univ : Set (Fin k))).prod (hc.union (hc.image Inv.inv))).mono hr
  have he : ∃ T : Finset (Fin k × ℂ), (T : Set _) ⊆ R ∧
      ∀ y ∈ hull (chart s A), y j = 0 → ∃ t ∈ T, y t.1 = t.2 := by
    by_contra! hn
    obtain ⟨y,hy,hz,hg⟩ := avoid_countable j hs hn
    obtain ⟨G,hG,hc'⟩ := h s j hj.1 y hy hz
    obtain ⟨i,hi,hf⟩ := Finset.not_subset.mp (show ¬ F ⊆ G from fun ht => hj.2.not_ge ((Finset.card_le_card ht).trans hG))
    obtain ⟨hi',hy'⟩ := hc' i hf
    apply hg (i,y i) _ rfl
    refine ⟨hi,hi',?_⟩
    by_cases ht : i ∈ s
    · exact .inr ⟨flip s y i,hy',by simp [flip,ht]⟩
    exact .inl (by simpa only [flip,ht,if_false] using hy')
  obtain ⟨T,hT,ht⟩ := he
  exact ⟨T,fun _ hi => ⟨(hT hi).1,(hT hi).2.1⟩,fun _ _ => ht⟩

theorem Narrow.finite_set (h : Narrow A C) (hc : C.Countable) : ∃ B : Set ℂ, B.Finite ∧ Narrow A B := by
  classical
  choose T ht he using narrow_cover h hc
  let V := ⋃ s, ⋃ j, ⋃ F, Prod.snd '' (T s j F : Set (Fin k × ℂ))
  have hv : V.Finite := finite_iUnion fun _ => finite_iUnion fun _ => finite_iUnion fun _ =>
    (Finset.finite_toSet _).image _
  let B := V ∪ Inv.inv '' V
  refine ⟨B,hv.union (hv.image _),fun s j hj y hy hz => ?_⟩
  let H := fun i => (i ∈ s → y i ≠ 0) ∧ flip s y i ∈ B
  let F := Finset.univ.filter fun i => ¬H i
  have hf (i) : i ∈ F ↔ ¬H i := by simp [F]
  refine ⟨F,?_,fun i hi => not_not.mp (mt (hf i).mpr hi)⟩
  by_contra! hh
  obtain ⟨t,hT,heq⟩ := he s j F hj hh y hy hz
  obtain ⟨hi,hn⟩ := ht s j F t hT
  have hg : y t.1 ∈ V := by
    rw [heq]
    exact mem_iUnion.mpr ⟨s,mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨F,t,hT,rfl⟩⟩⟩
  apply (hf t.1).mp hi
  refine ⟨heq.symm ▸ hn,?_⟩
  unfold flip
  split_ifs
  · exact .inr ⟨_,hg,rfl⟩
  exact .inl hg

end
end ZilberPink.Legendre.RealCM.Boundary
