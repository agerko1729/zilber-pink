import ZilberPink.PairLossSets

/-!
# Selecting summands that witness a prescribed orbit drop

With subadditive insertion costs, failure to increase
a monotone score by any pair implies that it is already
maximal. Integer values then give a linear bound on the
number of summands needed.
-/

namespace ZilberPink.Coordinates.PairLoss

open WeightedVariation
noncomputable section
variable {α : Type*} [DecidableEq α] {f : Finset α → ℤ} (hm : Monotone f)
    (ha : ∀ (i : α) (S T : Finset α),
      f (insert i (S ∪ T)) - f (S ∪ T) ≤ (f (insert i S) - f S) + (f (insert i T) - f T))

include hm ha in
theorem increase_pair {S H : Finset α} (hl : S ⊆ H) (hd : f S < f H) :
    ∃ i ∈ H, ∃ j ∈ H, f S < f (insert i (insert j S)) := by
  by_contra! hh
  have hn (K : Finset α) (hk : K ⊆ H) (i : α) (hi : i ∈ H) : f (insert i (S ∪ K)) ≤ f (S ∪ K) := by
    induction K using Finset.induction_on with
    | empty => simpa using hh i hi i hi
    | @insert j K hj ih =>
      have ht := ha i (S ∪ K) (insert j S)
      have he : (S ∪ K) ∪ insert j S = S ∪ insert j K := by ext; simp; tauto
      rw [he] at ht
      have he' := ih (fun _ h => hk (Finset.mem_insert_of_mem h))
      have hb := hh i hi j (hk (Finset.mem_insert_self _ _))
      have hm' : f S ≤ f (insert j S) := hm (Finset.subset_insert _ _)
      omega
  have hu (K : Finset α) (hk : K ⊆ H) : f (S ∪ K) ≤ f S := by
    induction K using Finset.induction_on with
    | empty => simp
    | @insert j K hj ih =>
      have ht : K ⊆ H := fun _ h => hk (Finset.mem_insert_of_mem h)
      rw [Finset.union_insert]
      exact (hn K ht j (hk (Finset.mem_insert_self _ _))).trans (ih ht)
  exact hd.not_ge (by simpa only [Finset.union_eq_right.mpr hl] using hu H (fun _ hx => hx))

include hm ha in
theorem select_score (h₀ : 0 ≤ f ∅) (H : Finset α) (n : ℕ) (h : (n : ℤ) ≤ f H) :
    ∃ S ⊆ H, S.card ≤ 2 * n ∧ (n : ℤ) ≤ f S := by
  induction n with
  | zero => exact ⟨∅,Finset.empty_subset _,le_rfl,h₀⟩
  | succ n ih =>
    obtain ⟨S,hS,hc,hn⟩ := ih (by omega)
    by_cases hh : (n : ℤ) < f S
    · exact ⟨S,hS,by omega,by omega⟩
    obtain ⟨i,hi,j,hj,ht⟩ := increase_pair hm ha hS (by omega)
    refine ⟨insert i (insert j S),Finset.insert_subset hi (Finset.insert_subset hj hS),?_,by omega⟩
    have hi' := Finset.card_insert_le i (insert j S)
    have hj' := Finset.card_insert_le j S
    omega

open Classical
variable {B : ModelObj} {w : ℤ} {Z Y : Subvariety B.X} (L : List (WeightedVariation B.M w))

theorem select_loss (h : Z ≤ Y) (n : ℕ) (hn : (n : ℤ) ≤ loss (sum L) Z Y) :
    ∃ S ⊆ L.toFinset, S.card ≤ 2 * n ∧ (n : ℤ) ≤ loss (sum S.toList) Z Y := by
  have h₀ : 0 ≤ score (w:=w) Z Y ∅ := sub_nonneg.mpr ((sum _).V.domain_mono h)
  exact select_score (score_mono h) (score_subadditive h) h₀ L.toFinset n ((score_list h L).symm ▸ hn)

theorem select_drop (h : Z ≤ Y) (he : (sum L).V.data.e Z < (sum L).V.data.e Y) :
    ∃ S ⊆ L.toFinset, S.card ≤ 2 * (sdim Y - sdim Z + 1).toNat ∧ (sum S.toList).V.data.e Z < (sum S.toList).V.data.e Y := by
  have hh := (sdim_strictMono B.smooth.1).monotone h
  change (sum L).V.data.a Z - sdim Z < (sum L).V.data.a Y - sdim Y at he
  obtain ⟨S,hS,hc,hk⟩ := select_loss L h (sdim Y - sdim Z + 1).toNat (by unfold loss; omega)
  refine ⟨S,hS,hc,?_⟩
  change (sum S.toList).V.data.a Z - sdim Z < (sum S.toList).V.data.a Y - sdim Y
  unfold loss at hk
  omega

end
end ZilberPink.Coordinates.PairLoss
