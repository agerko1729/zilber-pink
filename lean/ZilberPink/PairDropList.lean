import ZilberPink.PairDropTriple
import ZilberPink.MTListSingle
import ZilberPink.MovingFieldGeneric

/-!
# Detecting every strict orbit drop on a pair

The pairs use the given list of systems. Repeats are
allowed. Neither period ranks nor the sizes of arbitrary
abstract central tori have to be added across the list.
-/

namespace ZilberPink.Coordinates.PairDrop

open Set WeightedVariation
noncomputable section
variable {B : ModelObj} {w : ℤ} (L : List (WeightedVariation B.M w)) {U V : WeightedVariation B.M w}
    {Y Z : Subvariety B.X} {x : B.X}

theorem pair_representation (hu : U ∈ L) (hv : V ∈ L) :
    (sum L).V.LocalHodgeRepresentation (U.plus V).V :=
  representation_pair (quotient_of_mem hu).representation (quotient_of_mem hv).representation

private theorem cons_max (hx : x ∈ (Y : Set B.X))
    (h : ∀ W ∈ U :: L, ∀ T ∈ U :: L, (W.plus T).V.pointOrbitRank x = (W.plus T).V.data.a Y) :
    (sum (U :: L)).V.pointOrbitRank x = (sum (U :: L)).V.data.a Y := by
  induction L generalizing U with
  | nil =>
    rw [sum_singleton]
    exact (MovingField.left U U).max_of_max B.smooth hx (h U (by simp) U (by simp))
  | cons V L ih =>
    have hu (W : WeightedVariation B.M w) (hW : W ∈ U :: L) : W ∈ U :: V :: L := by
      rcases List.mem_cons.mp hW with rfl | hW
      · exact List.mem_cons_self ..
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hW)
    have h₁ := h U (List.mem_cons_self ..) V (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have h₂ := ih (U:=U) (fun W hW T hT => h W (hu W hW) T (hu T hT))
    have h₃ := ih (U:=V) (fun W hW T hT => h W (List.mem_cons_of_mem _ hW) T (List.mem_cons_of_mem _ hT))
    exact triple_max U V (sum L) hx h₁ h₂ h₃

theorem max_iff (hx : x ∈ (Y : Set B.X)) :
    (sum L).V.pointOrbitRank x = (sum L).V.data.a Y ↔
      ∀ U ∈ L, ∀ V ∈ L, (U.plus V).V.pointOrbitRank x = (U.plus V).V.data.a Y := by
  refine ⟨fun h _ hu _ hv => (pair_representation L hu hv).max_of_max B.smooth hx h,fun h => ?_⟩
  cases L with
  | nil =>
    obtain ⟨_,_,he⟩ := ((empty B.M w).V.domain_isGreatest Y).1
    exact he
  | cons U L => exact cons_max L hx h

theorem eq_iff (h : Z ≤ Y) :
    (sum L).V.data.a Z = (sum L).V.data.a Y ↔
      ∀ U ∈ L, ∀ V ∈ L, (U.plus V).V.data.a Z = (U.plus V).V.data.a Y := by
  obtain ⟨x,hx,he⟩ := ((sum L).V.domain_isGreatest Z).1
  have hm := (max_iff L hx).mp he
  rw [← he,max_iff L (h hx)]
  exact ⟨fun k U hu V hv => (hm U hu V hv).symm.trans (k U hu V hv),
    fun k U hu V hv => (hm U hu V hv).trans (k U hu V hv)⟩

theorem lt_iff (h : Z ≤ Y) :
    (sum L).V.data.a Z < (sum L).V.data.a Y ↔
      ∃ U ∈ L, ∃ V ∈ L, (U.plus V).V.data.a Z < (U.plus V).V.data.a Y := by
  constructor
  · intro hd
    by_contra! hc
    exact hd.ne ((eq_iff L h).mpr fun U hu V hv => le_antisymm ((U.plus V).V.domain_mono h) (hc U hu V hv))
  rintro ⟨U,hu,V,hv,hd⟩
  exact lt_of_le_of_ne ((sum L).V.domain_mono h) fun he => hd.ne ((eq_iff L h).mp he U hu V hv)

end
end ZilberPink.Coordinates.PairDrop
