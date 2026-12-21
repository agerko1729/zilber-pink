import ZilberPink.BKUConstantGainPadding

/-!
# Finiteness of optimal points from competitors on one power

Only the ordinary power at the tested arity enters the arithmetic
hypothesis. Strictly increasing excess can then be enforced on
all ordered sublists up to that arity.
-/

namespace ZilberPink.Coordinates.RelativeExcess

open ModelObj Set
noncomputable section
variable {B : ModelObj} {w : ℤ} (hb : B.M.StableOverAlgebraics) (W : WeightedVariation B.M w)
    {n : ℕ} (hf : CMSweep.ArithmeticCompetitors (S:=origin.power B n) (origin.joint B W n).V)

include hf in
private theorem next_at_power (hn : (points W).Infinite) (l : List B.X) (hl : l.length < n) :
    ∃ x ∈ points W, x ∉ l ∧ ∀ k, List.Sublist k l → value hb W k < value hb W (x :: k) := by
  classical
  let D (k : List B.X) := {x ∈ points W | value hb W (x :: k) ≤ value hb W k}
  let S := (l.toFinset : Set B.X) ∪ ⋃ k ∈ (l.sublists.toFinset : Set (List B.X)), D k
  have hs : S.Finite := l.toFinset.finite_toSet.union
    (l.sublists.toFinset.finite_toSet.biUnion fun k hk =>
      finite_no_increase_of_power hb W hf k
        ((List.mem_sublists.mp (List.mem_toFinset.mp hk)).length_le.trans_lt hl))
  obtain ⟨x,hx,he⟩ := not_subset.mp (show ¬ points W ⊆ S from fun ht => hn (hs.subset ht))
  refine ⟨x,hx,fun ht => he (.inl (List.mem_toFinset.mpr ht)),fun k hk => ?_⟩
  by_contra! ht
  exact he (.inr (mem_iUnion₂.mpr ⟨k,List.mem_toFinset.mpr (List.mem_sublists.mpr hk),hx,ht⟩))

include hf in
theorem finite_of_growth_at_power
    (hg : ∀ l : List B.X, l.length = n → l.Nodup → (∀ x ∈ l, x ∈ points W) →
      ∃ k, List.Sublist k l ∧ value hb W k < (k.length : ℤ)) : (points W).Finite := by
  by_contra hn
  have h (m : ℕ) (hm : m ≤ n) :
      ∃ l : List B.X, l.length = m ∧ l.Nodup ∧ (∀ x ∈ l, x ∈ points W) ∧ Increases hb W l := by
    induction m with
    | zero => exact ⟨[],rfl,by simp,by simp,trivial⟩
    | succ m ih =>
      obtain ⟨l,hl,hd,ho,hi⟩ := ih (by omega)
      obtain ⟨x,hx,he,hh⟩ := next_at_power hb W hf hn l (by omega)
      exact ⟨x :: l,by rw [List.length_cons,hl],List.nodup_cons.mpr ⟨he,hd⟩,
        by simpa only [List.forall_mem_cons] using And.intro hx ho,hi,hh⟩
  obtain ⟨l,hl,hd,ho,hi⟩ := h n le_rfl
  obtain ⟨k,hk,ht⟩ := hg l hl hd ho
  exact ht.not_ge (length_le_value hb W (increases_sublist hb W hk hi))

include hf in
theorem finite_of_one_power
    (hg : ∀ l : List B.X, l.length = n → (∀ x ∈ l, x ∈ points W) → value hb W l < (n:ℤ)) :
    (points W).Finite :=
  finite_of_growth_at_power hb W hf fun l hl _ ho => ⟨l,List.Sublist.refl l,by rw [hl];exact hg l hl ho⟩

end
end ZilberPink.Coordinates.RelativeExcess
