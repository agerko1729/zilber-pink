import ZilberPink.ProjectiveConnected

/-! # A criterion for closedness by testing every irreducible subvariety -/

namespace ZilberPink.Coordinates.ProjectiveModel

open TopologicalSpace Set

variable {X : Type} [TopologicalSpace X] {n : ℕ}

theorem isClosed_of_generic_avoidance (M : ProjectiveModel X n) {A : Set X}
    (h : ∀ Z : Subvariety X, ¬ (Z : Set X) ⊆ A →
      ∃ E : Set X, IsClosed E ∧ ¬ (Z : Set X) ⊆ E ∧ (Z : Set X) ∩ A ⊆ E) : IsClosed A := by
  letI := M.noetherian
  have wf : WellFounded ((· < ·) : Closeds X → Closeds X → Prop) := wellFounded_lt
  have aux (B : Closeds X) : IsClosed ((B : Set X) ∩ A) := by
    induction B using wf.induction with
    | h B ih =>
      obtain ⟨F,hF,hc,hi,he⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible B.isClosed
      have hj (T : Set X) (ht : T ∈ F) : IsClosed (T ∩ A) := by
        by_cases ha : T ⊆ A
        · rw [inter_eq_left.mpr ha];exact hc T ht
        obtain ⟨E,hE,hn,hh⟩ := h ⟨T,hi T ht,hc T ht⟩ ha
        let C : Closeds X := ⟨T ∩ E,(hc T ht).inter hE⟩
        have hb : T ⊆ (B : Set X) := by rw [he];exact subset_sUnion_of_mem ht
        have hlt : C < B := lt_of_le_of_ne (inter_subset_left.trans hb) (fun h' => hn ((hb.trans h'.ge).trans inter_subset_right))
        have eq : T ∩ A = (C : Set X) ∩ A :=
          Subset.antisymm (fun t h => ⟨⟨h.1,hh h⟩,h.2⟩) (fun t h => ⟨h.1.1,h.2⟩)
        rw [eq];exact ih C hlt
      rw [he,sUnion_eq_biUnion,iUnion₂_inter]
      exact hF.isClosed_biUnion hj
  simpa using aux ⊤

end ZilberPink.Coordinates.ProjectiveModel
