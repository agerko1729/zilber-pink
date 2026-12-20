import ZilberPink.ShortPowerCriterion
import ZilberPink.AAJPair

/-! Joining numerical matches without independence of either pair of fibers. -/

namespace ZilberPink.Coordinates.ShortPower

open Set Function ModelObj WeightedVariation
noncomputable section

variable {A B : ModelObj} {w : ℤ} {d : ℕ}


variable {U V : WeightedVariation A.M w} {W : WeightedVariation B.M w}

private theorem rank_le (h : U.V.LocalHodgeRepresentation V.V) (x : A.X) :
    V.V.pointOrbitRank x ≤ U.V.pointOrbitRank x := by
  letI := A.M.t1
  rw [←V.V.domain_point,←U.V.domain_point]
  exact h.orbit_le _

theorem join_at (U V : WeightedVariation A.M w) (L K : List (WeightedVariation A.M w)) {x : A.X}
    (hu : (U.plus (sum L)).V.pointOrbitRank x = (sum L).V.pointOrbitRank x)
    (hv : (V.plus (sum K)).V.pointOrbitRank x = (sum K).V.pointOrbitRank x) :
    ((U.plus V).plus (sum (L ++ K))).V.pointOrbitRank x = (sum (L ++ K)).V.pointOrbitRank x := by
  let S := (U.plus (sum L)).plus (V.plus (sum K))
  let T := (sum L).plus (sum K)
  have hq : (sum (L ++ K)).V.LocalHodgeRepresentation T.V := representation_pair
    (quotient_of_sublist (List.sublist_append_left L K)).representation
    (quotient_of_sublist (List.sublist_append_right L K)).representation
  have hs : S.V.pointOrbitRank x = T.V.pointOrbitRank x :=
    point_rank_plus_of_representation (MovingField.right U (sum L)) (MovingField.right V (sum K)) x hu hv
  have hl := MovingField.left (U.plus (sum L)) (V.plus (sum K))
  have hr := MovingField.right (U.plus (sum L)) (V.plus (sum K))
  have hk : S.V.LocalHodgeRepresentation ((U.plus V).plus (sum (L ++ K))).V := by
    apply representation_pair
    · exact representation_pair (hl.trans (MovingField.left U _)) (hr.trans (MovingField.left V _))
    apply representation_sum
    intro C hC
    rcases List.mem_append.mp hC with hh | hh
    · exact (hl.trans (MovingField.right U _)).trans (quotient_of_mem hh).representation
    exact (hr.trans (MovingField.right V _)).trans (quotient_of_mem hh).representation
  exact le_antisymm (((rank_le hk x).trans_eq hs).trans (rank_le hq x))
    (rank_le (MovingField.right _ _) x)

private theorem matches_iff_list : Matches V W ↔ ∀ x : A.X, ∃ L : List (WeightedVariation A.M w),
    (∀ T ∈ L, ∃ (f : A.X → B.X) (hf : A.M.RegularInCharts B.M f), pullback hf W = T) ∧
    (V.plus (sum L)).V.pointOrbitRank x = (sum L).V.pointOrbitRank x := by
  constructor
  · intro h x
    obtain ⟨k,y,hy⟩ := h x
    let hc := A.M.regular_const (origin.power B k).M y
    refine ⟨(origin.slotList B W k).map (pullback hc),?_,?_⟩
    · intro T hT
      obtain ⟨R,hR,rfl⟩ := List.mem_map.mp hT
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hR
      exact ⟨_,(origin.slot_regular B k j).comp hc,rfl⟩
    rw [←pullback_sum]
    exact hy
  intro h x
  obtain ⟨L,hL,he⟩ := h x
  choose f hf hr using fun j : Fin L.length => hL (L.get j) (L.get_mem j)
  let hc := A.M.regular_const origin.M (Classical.arbitrary origin.X)
  let F := A.regular_powerMap origin B hc hf
  let T := pullback F (origin.joint B W L.length)
  have ht : T = sum L := by
    rw [show T = _ from A.pullback_joint_powerMap origin B W hc hf]
    simp only [hr,List.ofFn_get]
  rw [←ht] at he
  exact ⟨L.length,A.powerMap origin B (fun _ => Classical.arbitrary origin.X) f x,he⟩

theorem Matches.plus (h : Matches U W) (k : Matches V W) : Matches (U.plus V) W := by
  apply matches_iff_list.mpr
  intro x
  obtain ⟨L,hL,hl⟩ := matches_iff_list.mp h x
  obtain ⟨K,hK,hk⟩ := matches_iff_list.mp k x
  refine ⟨L ++ K,?_,join_at U V L K hl hk⟩
  exact fun T hT => (List.mem_append.mp hT).elim (hL T) (hK T)

theorem Matches.pullback {C : ModelObj} (h : Matches V W) {f : C.X → A.X}
    (hf : C.M.RegularInCharts A.M f) : Matches (pullback hf V) W :=
  fun x => h (f x)

end
end ZilberPink.Coordinates.ShortPower
