import ZilberPink.SpecialComponent

namespace ZilberPink.Coordinates.Variation

open Set

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r)

theorem exists_countable_closed_group_lt (hV : V.ClosedTransported) (k : ℕ) :
    ∃ C : Set (Set X), C.Countable ∧ (∀ A ∈ C, IsClosed A) ∧
      ⋃₀ C = {x | V.dimPointLie x < k} := by
  let C := {A : Set X | ∃ y, V.dimPointLie y < k ∧ A = V.transported y (V.markedGroup y y)}
  refine ⟨C, V.countable_transported.mono ?_, ?_, ?_⟩
  · rintro _ ⟨y, _, rfl⟩
    exact ⟨y, y, V.covers y, rfl⟩
  · rintro _ ⟨y, _, rfl⟩
    exact hV y y (V.covers y)
  · ext x
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, hx⟩
      have hi := V.covers y
      have h := V.transported_rank (V.markedGroup_rational hi) hx
      exact (h.trans_eq (V.chart_finrank hi).symm).trans_lt hy
    · intro hx
      exact ⟨_, ⟨x, hx, rfl⟩, V.mem_transported (V.covers x) Subset.rfl⟩

theorem very_general_group [IrreducibleSpace X] (hV : V.ClosedTransported) (Y : Subvariety X) :
    ∃ C : Set (Set X), C.Countable ∧ (∀ A ∈ C, IsClosed A ∧ ¬ (Y : Set X) ⊆ A) ∧
      ∀ x ∈ (Y : Set X), V.dimPointLie x = V.data.g Y ↔ x ∉ ⋃₀ C := by
  obtain ⟨C, hc, hcl, he⟩ := V.exists_countable_closed_group_lt hV (V.data.g Y)
  obtain ⟨y, hy, hm⟩ := (V.group_isGreatest Y).1
  refine ⟨C, hc, fun A hA => ⟨hcl A hA, fun hsub => ?_⟩, ?_⟩
  · have h : y ∈ ⋃₀ C := ⟨A, hA, hsub hy⟩
    rw [he] at h
    exact hm.not_lt h
  · intro x hx
    rw [he, mem_setOf_eq, not_lt]
    exact ⟨fun h => h.ge, le_antisymm ((V.group_isGreatest Y).2 ⟨x, hx, rfl⟩)⟩

end ZilberPink.Coordinates.Variation
