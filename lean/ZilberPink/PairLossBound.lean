import ZilberPink.PairLossSelect
import ZilberPink.CMSweepCompetitors

/-!
# Bounding all strict drops by testing short sums

Each proper closed exceptional set lies inside the same
irreducible input. A finite union of these sets is still
proper. The competing subvarieties may be subject to
an arbitrary common predicate.
-/

namespace ZilberPink.Coordinates.PairLoss

open WeightedVariation Set Classical
noncomputable section
variable {B : ModelObj} {w : ℤ}
local notation "W" => WeightedVariation B.M w
variable {Z Y : Subvariety B.X} (L : List (WeightedVariation B.M w))

def Bound (P : Subvariety B.X → Prop) (U : W) (Y : Subvariety B.X) : Prop :=
  ∃ D : Set B.X, IsClosed D ∧ D ⊂ (Y : Set B.X) ∧ ∀ Z ≤ Y, P Z → U.V.data.e Z < U.V.data.e Y → (Z : Set B.X) ⊆ D

theorem bound_true (U : W) : Bound (fun _ => True) U Y ↔ U.V.BoundsDrops Y := by
  simp only [Bound,Variation.BoundsDrops,true_implies]

theorem drop_of_subset {K : List W} (hk : K ⊆ L) (h : Z ≤ Y) (he : (sum K).V.data.e Z < (sum K).V.data.e Y) :
    (sum L).V.data.e Z < (sum L).V.data.e Y := by
  have hi : (sum L).V.LocalHodgeRepresentation (sum K).V :=
    representation_sum K fun _ ha => (quotient_of_mem (hk ha)).representation
  have hl := loss_le _ _ h hi
  unfold loss at hl
  simp only [Variation.source_defect_sdim] at he ⊢
  omega

private theorem bound_union (P : Subvariety B.X → Prop) (H : Finset (Finset W))
    (hh : ∀ S ∈ H, Bound P (sum S.toList) Y) :
    ∃ D : Set B.X, IsClosed D ∧ D ⊂ (Y : Set B.X) ∧ ∀ S ∈ H, ∀ Z ≤ Y, P Z →
      (sum S.toList).V.data.e Z < (sum S.toList).V.data.e Y → (Z : Set B.X) ⊆ D := by
  induction H using Finset.induction_on with
  | empty => exact ⟨∅,isClosed_empty,Y.isIrreducible.nonempty.empty_ssubset,by simp⟩
  | @insert i H hi ih =>
    obtain ⟨A,hA,ha,h₁⟩ := hh i (Finset.mem_insert_self ..)
    obtain ⟨C,hC,hc,h₂⟩ := ih fun _ h => hh _ (Finset.mem_insert_of_mem h)
    have hn : ¬ (Y : Set B.X) ⊆ A ∪ C := fun h =>
      (isPreirreducible_iff_isClosed_union_isClosed.mp Y.isIrreducible.2 A C hA hC h).elim ha.not_ge hc.not_ge
    refine ⟨A ∪ C,hA.union hC,lt_iff_le_not_ge.mpr ⟨union_subset ha.le hc.le,hn⟩,?_⟩
    intro S hS Z hZ hp he
    rcases Finset.mem_insert.mp hS with rfl | hS
    · exact (h₁ Z hZ hp he).trans subset_union_left
    exact (h₂ S hS Z hZ hp he).trans subset_union_right

theorem bound_iff (P : Subvariety B.X → Prop) (n : ℕ) (hd : ∀ Z ≤ Y, P Z → sdim Y - sdim Z < n) :
    Bound P (sum L) Y ↔ ∀ K : List W, K ⊆ L → K.length ≤ 2 * n → Bound P (sum K) Y := by
  constructor
  · rintro ⟨D,hD,hn,hh⟩ K hK _
    exact ⟨D,hD,hn,fun Z hZ hp he => hh Z hZ hp (drop_of_subset L hK hZ he)⟩
  intro h
  let H := L.toFinset.powerset.filter (fun S => S.card ≤ 2 * n)
  have hh (S : Finset W) (hS : S ∈ H) : Bound P (sum S.toList) Y := by
    obtain ⟨hl,hc⟩ := Finset.mem_filter.mp hS
    refine h S.toList (fun x hx => List.mem_toFinset.mp (Finset.mem_powerset.mp hl (Finset.mem_toList.mp hx))) ?_
    simpa using hc
  obtain ⟨D,hD,hn,hb⟩ := bound_union P H hh
  refine ⟨D,hD,hn,fun Z hZ hp he => ?_⟩
  obtain ⟨S,hs,hc,ht⟩ := select_drop L hZ he
  have h₀ := hd Z hZ hp
  exact hb S (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hs,by omega⟩) Z hZ hp ht

theorem boundsDrops_iff (n : ℕ) (hd : sdim Y < n) :
    (sum L).V.BoundsDrops Y ↔ ∀ K : List W, K ⊆ L → K.length ≤ 2 * n → (sum K).V.BoundsDrops Y := by
  have h₀ (Z : Subvariety B.X) : 0 ≤ sdim Z := Int.natCast_nonneg _
  simpa only [bound_true] using bound_iff L (Y:=Y) (fun _ => True) n (fun Z _ _ => (sub_le_self _ (h₀ Z)).trans_lt hd)

theorem boundsArithmeticDrops_iff (n : ℕ) (hd : sdim Y < n) :
    (sum L).V.BoundsArithmeticDrops Y ↔
      ∀ K : List W, K ⊆ L → K.length ≤ 2 * n → (sum K).V.BoundsArithmeticDrops Y :=
  bound_iff L (fun Z => Chow.DefinedOverAlgebraics B.M.chow (Z : Set B.X)) n
    (fun Z _ _ => (sub_le_self _ (show 0 ≤ sdim Z from Int.natCast_nonneg _)).trans_lt hd)

end
end ZilberPink.Coordinates.PairLoss
