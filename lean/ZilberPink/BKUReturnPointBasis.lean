import ZilberPink.BKUReturnAdjoin

/-!
# Keeping an independent sublist on a prescribed input

Add a summand only if it increases the orbit dimension.
An equal-rank projection stays equal at every point of the
input. It also stays equal upon adjoining another summand.
-/

namespace ZilberPink.Coordinates.RankOneProducts

open Set WeightedVariation MovingField
noncomputable section
variable {B : ModelObj} {w : ℤ} {Y : Subvariety B.X}
local notation "W" => WeightedVariation B.M w

theorem rank_eq_at_of_sublist {L K : List W} (hk : K.Sublist L) (he : (sum L).V.data.a Y = (sum K).V.data.a Y)
    {x : B.X} (hx : x ∈ (Y : Set B.X)) : (sum L).V.pointOrbitRank x = (sum K).V.pointOrbitRank x := by
  have h := (quotient_of_sublist hk).representation
  have hm := h.increment B.smooth (show point x ≤ Y from singleton_subset_iff.mpr hx)
  have hl := h.orbit_le (point x)
  rw [he,Variation.domain_point,Variation.domain_point] at hm
  rw [Variation.domain_point,Variation.domain_point] at hl
  omega

private theorem rank_cons_eq (U : W) {L K : List W} (hk : K.Sublist L)
    (he : (sum L).V.data.a Y = (sum K).V.data.a Y) :
    (sum (U :: L)).V.data.a Y = (sum (U :: K)).V.data.a Y := by
  apply le_antisymm _ ((quotient_of_sublist (hk.cons_cons U)).orbit_le Y)
  obtain ⟨x,hx,hm⟩ := ((sum (U :: L)).V.domain_isGreatest Y).1
  have hr : (sum (U :: L)).V.pointOrbitRank x = (sum (U :: K)).V.pointOrbitRank x :=
    point_rank_plus_of_representation (U := U) (A := U) (.refl _) (quotient_of_sublist hk).representation
      x rfl (rank_eq_at_of_sublist hk he hx)
  rw [←hm,hr]
  exact ((sum (U :: K)).V.domain_isGreatest Y).2 ⟨x,hx,rfl⟩

theorem rank_cons_le (U : W) (L : List W) (Y : Subvariety B.X) :
    (sum (U :: L)).V.data.a Y ≤ U.V.data.a Y + (sum L).V.data.a Y :=
  U.V.directSum_domain_le (sum L).V (U.weight.trans (sum L).weight.symm) Y

theorem exists_independent_list (L : List W) (hL : ∀ U ∈ L, U.V.data.a Y ≤ 1) :
    ∃ K : List W, K.Sublist L ∧ (sum K).V.data.a Y = (K.length : ℤ) ∧ (sum L).V.data.a Y = (sum K).V.data.a Y := by
  induction L with
  | nil =>
    refine ⟨[],.refl _,?_,rfl⟩
    obtain ⟨x,_,hx⟩ := ((empty B.M w).V.domain_isGreatest Y).1
    have hh : (empty B.M w).V.pointOrbitRank x = 0 := by
      apply Filtered.rank_eq_zero_of_le
      intro T _
      rw [Subsingleton.elim (α := Mat 0) T 0]
      exact Submodule.zero_mem _
    exact hx.symm.trans hh
  | cons U L ih =>
    obtain ⟨K,hK,hk,he⟩ := ih fun V hv => hL V (List.mem_cons_of_mem U hv)
    have ht := rank_cons_eq U hK he
    by_cases hh : (sum (U :: K)).V.data.a Y = (sum K).V.data.a Y
    · exact ⟨K,hK.cons U,hk,ht.trans hh⟩
    refine ⟨U :: K,hK.cons_cons U,?_,ht⟩
    have h₁ : (sum K).V.data.a Y ≤ (sum (U :: K)).V.data.a Y := (right U (sum K)).orbit_le Y
    have h₂ := rank_cons_le U K Y
    have hu := hL U (List.mem_cons_self ..)
    rw [List.length_cons]
    omega

theorem domain_le_length (L : List W) (hL : ∀ U ∈ L, U.V.data.a Y ≤ 1) :
    (sum L).V.data.a Y ≤ (L.length : ℤ) := by
  obtain ⟨K,hK,hk,he⟩ := exists_independent_list L hL
  rw [he,hk]
  exact_mod_cast hK.length_le

end
end ZilberPink.Coordinates.RankOneProducts
