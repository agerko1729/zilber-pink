import ZilberPink.LogDegreeTrace

/-!
# Bounding splitting degrees from sums across sufficiently large gaps
-/

namespace ZilberPink.Coordinates.LogDegree

open Finset
variable {r : ℕ} {a : Fin r → ℤ} {m C : ℤ}

def Gap (a : Fin r → ℤ) (m : ℤ) (S : Finset (Fin r)) : Prop :=
  ∀ i ∉ S, ∀ j ∈ S, a i + m ≤ a j

private theorem upper (hm : 0 ≤ m) (hC : 0 ≤ C)
    (h : ∀ S, Gap a m S → (∑ j ∈ S, a j) ≤ C) (i : Fin r) :
    a i ≤ C + (r:ℤ)*m := by
  let L := fun i => univ.filter (fun j => a j < a i)
  have hL (i j) : j ∈ L i ↔ a j < a i := by simp only [L,mem_filter,mem_univ,true_and]
  have hh : ∀ n : ℕ, ∀ i, (L i).card = n → a i ≤ C + (n:ℤ)*m := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro i hi
      by_cases he : ∃ j ∈ L i, a i < a j + m
      · obtain ⟨j,hj,ht⟩ := he
        have hsub : L j ⊂ L i := Finset.ssubset_iff_subset_ne.mpr ⟨fun k hk => (hL i k).mpr
          (((hL j k).mp hk).trans ((hL i j).mp hj)),fun he => lt_irrefl _ ((hL j j).mp (he.symm ▸ hj))⟩
        have hc := (card_lt_card hsub).trans_eq hi
        have hj' := ih _ hc j rfl
        have hle : ((L j).card:ℤ)+1 ≤ n := by omega
        have hmul := mul_le_mul_of_nonneg_right hle hm
        linarith
      let S := (L i)ᶜ
      have hs (j) : j ∈ S ↔ a i ≤ a j := by rw [mem_compl,hL,not_lt]
      have hg : Gap a m S := by
        intro j hj k hk
        have hj' := (hL i j).mpr (lt_of_not_ge (mt (hs j).mpr hj))
        exact (le_of_not_gt (fun ht => he ⟨j,hj',ht⟩)).trans ((hs k).mp hk)
      have ht : a i ≤ C := by
        by_cases hn : 0 ≤ a i
        · exact (single_le_sum (fun j hj => hn.trans ((hs j).mp hj)) ((hs i).mpr le_rfl)).trans (h S hg)
        exact (le_of_not_ge hn).trans hC
      exact ht.trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hm))
  have hr : (L i).card ≤ r := by simpa only [Fintype.card_fin] using (L i).card_le_univ
  exact (hh _ i rfl).trans (by gcongr)

theorem bound_of_gaps (hm : 0 ≤ m) (hC : 0 ≤ C)
    (h : ∀ S, Gap a m S → |∑ j ∈ S, a j| ≤ C) (i : Fin r) :
    |a i| ≤ 2*C + (r:ℤ)*m := by
  have hi := upper hm hC (fun S hs => (abs_le.mp (h S hs)).2) i
  have hc : ∀ S, Gap (fun j => -a j) m S → (∑ j ∈ S, -a j) ≤ 2*C := by
    intro S hs
    have ht : Gap a m Sᶜ := by
      intro j hj k hk
      have := hs k (mem_compl.mp hk) j (not_not.mp (mt mem_compl.mpr hj))
      dsimp only at this
      omega
    have hu := (abs_le.mp (h Sᶜ ht)).2
    have hv := (abs_le.mp (h univ (fun _ hn => (hn (mem_univ _)).elim))).1
    rw [← sum_add_sum_compl S a] at hv
    rw [sum_neg_distrib]
    omega
  have hj := upper hm (by omega) hc i
  change -a i ≤ _ at hj
  exact abs_le.mpr ⟨by omega,by omega⟩

end ZilberPink.Coordinates.LogDegree
