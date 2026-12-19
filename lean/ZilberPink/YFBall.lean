import ZilberPink.YFBounded
import Mathlib.Data.Set.Card

/-!
# Short products in an infinite monoid image
-/

namespace ZilberPink.Energy

open Set

variable {F M : Type*} [Monoid F] [Monoid M] {S : Set F} {i j : ℕ} {a b : F}
    (ρ : F →* M)

theorem tests_mono (h : i ≤ j) : tests S i ⊆ tests S j := by
  rintro _ ⟨w, hw, hl, rfl⟩
  exact ⟨w, hw, hl.trans h, rfl⟩

theorem one_mem_tests (S : Set F) (n : ℕ) : 1 ∈ tests S n := ⟨[], by simp, Nat.zero_le _, rfl⟩

theorem tests_mul (h : a ∈ tests S i) (k : b ∈ tests S j) : a * b ∈ tests S (i + j) := by
  obtain ⟨w, hw, hl, rfl⟩ := h
  obtain ⟨v, hv, hk, rfl⟩ := k
  refine ⟨w ++ v, fun x hx => (List.mem_append.mp hx).elim (hw x) (hv x), ?_, List.prod_append⟩
  rw [List.length_append]
  exact Nat.add_le_add hl hk

theorem image_tests_stationary (hs : Submonoid.closure S = ⊤)
    (he : ρ '' tests S (i + 1) ⊆ ρ '' tests S i) : range ρ ⊆ ρ '' tests S i := by
  rintro _ ⟨x, rfl⟩
  have h : x ∈ Submonoid.closure S := by rw [hs]; trivial
  obtain ⟨w, hw, rfl⟩ := Submonoid.exists_list_of_mem_closure h
  clear h
  induction w with
  | nil => exact ⟨1, one_mem_tests S i, rfl⟩
  | cons a w ih =>
    obtain ⟨b, ⟨v, hv, hl, rfl⟩, hb⟩ := ih (fun x hx => hw x (List.mem_cons_of_mem _ hx))
    refine he ⟨(a :: v).prod, ⟨a :: v, ?_, Nat.succ_le_succ hl, rfl⟩, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hw _ (List.mem_cons_self ..)
      exact hv _ hx
    simp only [List.prod_cons, map_mul, hb]

theorem image_tests_growth (hs : S.Finite) (hg : Submonoid.closure S = ⊤)
    (hi : (range ρ).Infinite) (n : ℕ) : n < (ρ '' tests S n).ncard := by
  have hf (i : ℕ) := (finite_tests hs i).image ρ
  induction n with
  | zero => exact (ncard_pos (hf _)).mpr ⟨ρ 1, 1, one_mem_tests S 0, rfl⟩
  | succ n ih =>
    have he : ρ '' tests S n ⊂ ρ '' tests S (n + 1) :=
      ssubset_iff_subset_not_subset.mpr ⟨image_mono (tests_mono (Nat.le_succ _)),
        fun h => hi ((hf n).subset (image_tests_stationary ρ hg h))⟩
    exact (Nat.succ_le_of_lt ih).trans_lt (ncard_lt_ncard he (hf _))

end ZilberPink.Energy
