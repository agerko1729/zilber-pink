import ZilberPink.SpinDimensionBlocks
import ZilberPink.SpinDimensionList

/-! Exact rank-drop criterion and persistence of rank bounds for finite ternary presentations. -/

namespace ZilberPink.Fuchsian.SpinSquare.Dimension

open Coordinates Matrix Module Function Set WeightedVariation HodgeSum
noncomputable section

variable {ι : Type} [Fintype ι] {r s : ℕ}
  {a : Fin r → ℤ} {Q : Square r ℚ} {B : Mat r} {b : Fin s → ℤ} {S : Square s ℚ} {C : Mat s}
  {F G : ι → Frame} {P : ι → MTQuotient r 3} {P' : ι → MTQuotient s 3}
  (h : Splits F P a B) (hB : Polarized 0 a Q B)

include h in
theorem Splits.rank_le : Joint.rank hB ≤ Fintype.card ι := by
  rw [h.rank_eq hB]
  simpa only [Finset.length_toList,Finset.card_univ] using size_le F Finset.univ.toList

include h in
theorem Splits.full_iff : Joint.rank hB = Fintype.card ι ↔
    ∀ i, (F i).rank = 1 ∧ ∀ j, i ≠ j → ¬(F i).Matches (F j) := by
  rw [h.rank_eq hB]
  simpa only [Finset.length_toList,Finset.card_univ,Finset.mem_toList,Finset.mem_univ,true_implies]
    using size_eq_length F Finset.univ.toList (Finset.nodup_toList _)

include h in
theorem Splits.drop_iff : Joint.rank hB < Fintype.card ι ↔
    (∃ i, (F i).rank = 0) ∨
      ∃ i j, i ≠ j ∧ (F i).rank = 1 ∧ (F j).rank = 1 ∧ (F i).Matches (F j) := by
  have he := h.full_iff hB
  constructor
  · intro hl
    by_cases hz : ∃ i, (F i).rank = 0
    · exact Or.inl hz
    have hr (i : ι) : (F i).rank = 1 := by
      have hb := (F i).bounds
      have hh : (F i).rank ≠ 0 := fun hh => hz ⟨i,hh⟩
      omega
    right
    by_contra hn
    exact hl.ne (he.mpr fun i => ⟨hr i,fun j hij h' => hn ⟨i,j,hij,hr i,hr j,h'⟩⟩)
  intro h'
  refine lt_of_le_of_ne (h.rank_le hB) fun hk => ?_
  have ht := he.mp hk
  rcases h' with ⟨i,hi⟩ | ⟨i,j,hij,_,_,hm⟩
  · have := (ht i).1
    omega
  exact (ht i).2 j hij hm

include h in
theorem Splits.compare (k : Splits G P' b C) (hC : Polarized 0 b S C)
    (hz : ∀ i, (F i).rank = 0 → (G i).rank = 0)
    (hp : ∀ i j, i ≠ j → (F i).rank = 1 → (F j).rank = 1 → (F i).Matches (F j) → (G i).Matches (G j)) :
    Joint.rank hC ≤ Joint.rank hB := by
  rw [h.rank_eq hB,k.rank_eq hC]
  exact compare_size F G hz hp _ (Finset.nodup_toList _)

end
end ZilberPink.Fuchsian.SpinSquare.Dimension
