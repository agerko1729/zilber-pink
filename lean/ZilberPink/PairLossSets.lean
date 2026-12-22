import ZilberPink.PairLossGeneric

/-!
# Finite sets of summands

The drop depends only on the systems present and is
unchanged by repetitions or a change of ordering.
-/

namespace ZilberPink.Coordinates.PairLoss

open WeightedVariation
noncomputable section
variable {B : ModelObj} {w : ℤ} {Z Y : Subvariety B.X}
local notation "W" => WeightedVariation B.M w
open Classical

private def Presents (S : Finset W) (U : W) : Prop :=
  ∀ T : W, T.V.LocalHodgeRepresentation U.V ↔ ∀ V ∈ S, T.V.LocalHodgeRepresentation V.V

private theorem Presents.rep {S T : Finset W} {U V : W} (h : Presents S U) (k : Presents T V)
    (hST : S ⊆ T) : V.V.LocalHodgeRepresentation U.V :=
  (h V).mpr fun A hA => (k V).mp (.refl _) A (hST hA)

private theorem presents_one (U : W) : Presents {U} U := by simp [Presents]

private theorem presents_list (L : List W) : Presents L.toFinset (sum L) := by
  intro T
  refine ⟨fun h V hV => h.trans (quotient_of_mem (List.mem_toFinset.mp hV)).representation,fun h => ?_⟩
  exact representation_sum _ fun V hV => h V (List.mem_toFinset.mpr hV)

private theorem presents_set (S : Finset W) : Presents S (sum S.toList) := by
  simpa only [Finset.toList_toFinset] using presents_list S.toList

private theorem Presents.plus {S T : Finset W} {U V : W} (h : Presents S U) (k : Presents T V) :
    Presents (S ∪ T) (U.plus V) := by
  intro A
  refine ⟨fun hl D hd => ?_,fun hl => representation_pair ((h A).mpr ?_) ((k A).mpr ?_)⟩
  · rcases Finset.mem_union.mp hd with hs | ht
    · exact (h A).mp (hl.trans (MovingField.left _ _)) D hs
    exact (k A).mp (hl.trans (MovingField.right _ _)) D ht
  · exact fun D hd => hl D (Finset.mem_union_left _ hd)
  exact fun D hd => hl D (Finset.mem_union_right _ hd)

private theorem Presents.insert (U : W) {S : Finset W} {V : W} (h : Presents S V) :
    Presents (insert U S) (U.plus V) := by
  rw [← Finset.singleton_union]
  exact (presents_one U).plus h

def score (Z Y : Subvariety B.X) (S : Finset W) := loss (sum S.toList) Z Y

private theorem Presents.score {S : Finset W} {V : W} (h : Presents S V) (hl : Z ≤ Y) :
    score Z Y S = loss V Z Y :=
  le_antisymm (loss_le _ _ hl ((presents_set S).rep h (fun _ hx => hx))) (loss_le _ _ hl (h.rep (presents_set S) (fun _ hx => hx)))

theorem score_singleton (h : Z ≤ Y) (U : W) : score Z Y {U} = loss U Z Y :=
  (presents_one U).score h

theorem score_pair (h : Z ≤ Y) (U V : W) : score Z Y {U,V} = loss (U.plus V) Z Y :=
  ((presents_one V).insert U).score h

theorem score_list (h : Z ≤ Y) (L : List W) : score Z Y L.toFinset = loss (sum L) Z Y :=
  (presents_list L).score h

theorem score_mono (h : Z ≤ Y) : Monotone (score (w:=w) Z Y) :=
  fun S T hST => loss_le _ _ h ((presents_set S).rep (presents_set T) hST)

theorem score_subadditive (h : Z ≤ Y) (U : W) (S T : Finset W) :
    score Z Y (insert U (S ∪ T)) - score Z Y (S ∪ T) ≤
      (score Z Y (insert U S) - score Z Y S) + (score Z Y (insert U T) - score Z Y T) := by
  have hs := presents_set S
  have ht := presents_set T
  have hu := hs.plus ht
  rw [(hu.insert U).score h,hu.score h,(hs.insert U).score h,(ht.insert U).score h]
  exact subadditive U (sum S.toList) (sum T.toList) h

end
end ZilberPink.Coordinates.PairLoss
