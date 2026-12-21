import ZilberPink.PairLossSets
import ZilberPink.MTListSingle

/-!
# Orbit loss contributed by the omitted summands

For different summands, only the additional loss of the first
summand relative to the second is counted. A diagonal term
counts loss on the single summand.
-/

namespace ZilberPink.Coordinates.PairLoss

open WeightedVariation Classical
noncomputable section
variable {B : ModelObj} {w : ℤ} {Z Y : Subvariety B.X}
local notation "W" => WeightedVariation B.M w

def directed (U T : W) (Z Y : Subvariety B.X) : ℤ :=
  if U = T then loss U Z Y else loss (U.plus T) Z Y - loss T Z Y

theorem directed_nonneg (U T : W) (h : Z ≤ Y) : 0 ≤ directed U T Z Y := by
  unfold directed
  split
  · exact sub_nonneg.mpr (U.V.domain_mono h)
  exact sub_nonneg.mpr (loss_le T (U.plus T) h (MovingField.right U T))

theorem directed_le_pair (U T : W) (h : Z ≤ Y) : directed U T Z Y ≤ loss (U.plus T) Z Y := by
  unfold directed
  split
  · exact loss_le U (U.plus T) h (MovingField.left U T)
  exact sub_le_self _ (sub_nonneg.mpr (T.V.domain_mono h))

theorem directed_anti (U T : W) {X : Subvariety B.X} (h : X ≤ Z) :
    directed U T Z Y ≤ directed U T X Y := by
  have hi := (MovingField.right U T).increment B.smooth h
  have ht := U.V.domain_mono h
  unfold directed loss
  split <;> omega

private theorem score_one (U : W) (h : Z ≤ Y) : score Z Y {U} = loss U Z Y := by
  simpa using score_list h [U]

private theorem score_two (U T : W) (h : Z ≤ Y) : score Z Y {U,T} = loss (U.plus T) Z Y := by
  have hh := score_list h [U,T]
  change score Z Y [U,T].toFinset = loss (U.plus (sum [T])) Z Y at hh
  simpa using hh

private theorem insert_bound (U : W) (S : Finset W) (h : Z ≤ Y) (hu : U ∉ S) :
    score Z Y (insert U S) - score Z Y S ≤ ∑ T ∈ insert U S, directed U T Z Y := by
  induction S using Finset.induction_on with
  | empty =>
    have h₀ : 0 ≤ score (w:=w) Z Y ∅ := sub_nonneg.mpr ((sum _).V.domain_mono h)
    simp only [Finset.insert_empty,Finset.sum_singleton,directed,if_true,score_one U h]
    omega
  | @insert T S hn ih =>
    have he : U ≠ T := fun e => hu (Finset.mem_insert.mpr (.inl e))
    have hU : U ∉ S := fun hh => hu (Finset.mem_insert_of_mem hh)
    have hT : T ∉ insert U S := by simp [he.symm,hn]
    have hs := score_subadditive h U {T} S
    rw [Finset.singleton_union,score_two U T h,score_one T h] at hs
    have hd : directed U T Z Y = loss (U.plus T) Z Y - loss T Z Y := if_neg he
    have heq : (∑ t ∈ insert U (insert T S), directed U t Z Y) =
        directed U T Z Y + ∑ t ∈ insert U S, directed U t Z Y := by
      rw [Finset.insert_comm U T, Finset.sum_insert hT]
    rw [heq,hd]
    exact hs.trans (add_le_add_right (ih hU) _)

/-- The sum uses only pairs with a first summand outside K.
Repeated entries of a list count just once. -/
theorem relative_le_pairs (L K : List W) (hk : K ⊆ L) (h : Z ≤ Y) :
    loss (sum L) Z Y - loss (sum K) Z Y ≤
      ∑ U ∈ L.toFinset \ K.toFinset, ∑ T ∈ L.toFinset, directed U T Z Y := by
  have hl : K.toFinset ⊆ L.toFinset := fun _ hv => List.mem_toFinset.mpr (hk (List.mem_toFinset.mp hv))
  have sub (S : Finset W) (hs : S ⊆ L.toFinset \ K.toFinset) :
      score Z Y (S ∪ K.toFinset) - score Z Y K.toFinset ≤
        ∑ U ∈ S, ∑ T ∈ L.toFinset, directed U T Z Y := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert U S hn ih =>
      have ht := Finset.mem_sdiff.mp (hs (Finset.mem_insert_self U S))
      have hu : U ∉ S ∪ K.toFinset := fun hh => (Finset.mem_union.mp hh).elim hn ht.2
      have hs' : S ⊆ L.toFinset \ K.toFinset := fun _ hx => hs (Finset.mem_insert_of_mem hx)
      have he := insert_bound U (S ∪ K.toFinset) h hu
      have hL : insert U (S ∪ K.toFinset) ⊆ L.toFinset :=
        Finset.insert_subset ht.1 (Finset.union_subset (hs'.trans Finset.sdiff_subset) hl)
      have hf : (∑ T ∈ insert U (S ∪ K.toFinset), directed U T Z Y) ≤ ∑ T ∈ L.toFinset, directed U T Z Y :=
        Finset.sum_le_sum_of_subset_of_nonneg hL (fun t _ _ => directed_nonneg U t h)
      rw [Finset.insert_union,Finset.sum_insert hn]
      have hg := ih hs'
      omega
  simpa only [Finset.sdiff_union_of_subset hl,score_list h] using sub _ (fun _ hx => hx)

theorem exists_pair_of_relative_loss (L K : List W) (hk : K ⊆ L) (h : Z ≤ Y)
    (ht : loss (sum K) Z Y < loss (sum L) Z Y) :
    ∃ U ∈ L, U ∉ K ∧ ∃ T ∈ L, 0 < directed U T Z Y := by
  have he := relative_le_pairs L K hk h
  by_contra! hn
  have hd : (∑ U ∈ L.toFinset \ K.toFinset, ∑ T ∈ L.toFinset, directed U T Z Y) ≤ 0 := by
    apply Finset.sum_nonpos
    intro U hu
    obtain ⟨hu,hk⟩ := Finset.mem_sdiff.mp hu
    exact Finset.sum_nonpos fun T ht => hn U (List.mem_toFinset.mp hu)
      (fun h' => hk (List.mem_toFinset.mpr h')) T (List.mem_toFinset.mp ht)
  omega

end
end ZilberPink.Coordinates.PairLoss
