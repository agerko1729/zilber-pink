import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Int.Order.Basic

/-!
# Optimal subvarieties as an order condition

Membership in `U` means eligibility as an irreducible subvariety of the input.
It is important to quantify over *all* strict enlargements in that input.
-/

namespace ZilberPink

variable {α : Type*} [PartialOrder α]

/-- The strict defect criterion of §8, following Habegger and Pila. -/
def Optimal (d : α → ℤ) (U : Set α) (x : α) : Prop :=
  x ∈ U ∧ ∀ y ∈ U, x < y → d x < d y

/-- The set of optima inside an input. -/
def optima (d : α → ℤ) (U : Set α) : Set α := {x | Optimal d U x}

/-- Maximality is relative to a specified class, ordered by inclusion. -/
def maximalMembers (U : Set α) : Set α := {x | x ∈ U ∧ ∀ y ∈ U, ¬ x < y}

theorem maximalMembers_union_subset (U V : Set α) :
    maximalMembers (U ∪ V) ⊆ maximalMembers U ∪ maximalMembers V := by
  rintro x ⟨hx | hx, hm⟩
  · exact Or.inl ⟨hx, fun y hy => hm y (Or.inl hy)⟩
  · exact Or.inr ⟨hx, fun y hy => hm y (Or.inr hy)⟩

/-- A bounded integer dimension strictly increasing with inclusion makes
strict enlargement terminate. -/
theorem exists_maximal_above (dim : α → ℤ) (U : Set α) (b : ℤ)
    (bound : ∀ y ∈ U, dim y ≤ b)
    (inc : ∀ y ∈ U, ∀ z ∈ U, y < z → dim y < dim z)
    {x : α} (hx : x ∈ U) : ∃ y ∈ maximalMembers U, x ≤ y := by
  suffices aux : ∀ n : ℕ, ∀ z ∈ U, b - dim z ≤ (n : ℤ) →
      ∃ y ∈ maximalMembers U, z ≤ y by
    exact aux (b - dim x).toNat x hx (by omega)
  intro n
  induction n with
  | zero =>
    intro z hz hn
    refine ⟨z, ⟨hz, ?_⟩, le_rfl⟩
    intro w hw hzw
    have := inc z hz w hw hzw
    have := bound w hw
    omega
  | succ n ih =>
    intro z hz hn
    by_cases h : ∃ w ∈ U, z < w
    · obtain ⟨w, hw, hzw⟩ := h
      have := inc z hz w hw hzw
      obtain ⟨v, hv, hwv⟩ := ih w hw (by omega)
      exact ⟨v, hv, hzw.le.trans hwv⟩
    · exact ⟨z, ⟨hz, fun w hw hzw => h ⟨w, hw, hzw⟩⟩, le_rfl⟩

/-- No lower bound on the defect is required to find a dominating optimum. -/
theorem exists_optimal_above (dim d : α → ℤ) (U : Set α) (b : ℤ)
    (bound : ∀ y ∈ U, dim y ≤ b)
    (inc : ∀ y ∈ U, ∀ z ∈ U, y < z → dim y < dim z)
    {x : α} (hx : x ∈ U) : ∃ y ∈ optima d U, x ≤ y ∧ d y ≤ d x := by
  let V : Set α := {z | z ∈ U ∧ d z ≤ d x}
  obtain ⟨y, ⟨⟨hy, hd⟩, hm⟩, hxy⟩ :=
    exists_maximal_above dim V b (fun z hz => bound z hz.1)
      (fun z hz w hw => inc z hz.1 w hw.1) (x := x) ⟨hx, le_rfl⟩
  refine ⟨y, ⟨hy, ?_⟩, hxy, hd⟩
  intro z hz hyz
  exact lt_of_not_ge (fun h => hm z ⟨hz, h.trans hd⟩ hyz)

end ZilberPink
