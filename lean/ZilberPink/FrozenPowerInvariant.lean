import ZilberPink.FrozenPowerInputs
import ZilberPink.AAJRank
import ZilberPink.MovingFieldRank

/-! Invariance of the bounded-dimensional test under passage to the moving adjoint. -/

namespace ZilberPink.Coordinates.ShortPower

open Set Function ModelObj WeightedVariation
noncomputable section

variable {A B : ModelObj} {w : ℤ} {d : ℕ}


variable {v : ℤ} {U : WeightedVariation A.M w} {V : WeightedVariation A.M v}

theorem Test.of_representation (h : Test d U) (hr : U.V.LocalHodgeRepresentation V.V) : Test d V := by
  let k := 2 * (d+1)
  have hh : (origin.joint A U k).V.LocalHodgeRepresentation (origin.joint A V k).V := by
    unfold joint slotList
    rw [←List.ofFn_eq_map,←List.ofFn_eq_map]
    exact representation_ofFn hr (origin.slot_regular A k)
  exact Inputs.representation h hh

theorem test_iff_same_rank (d : ℕ) (hr : U.V.LocalHodgeRepresentation V.V)
    (he : ∀ x, U.V.pointOrbitRank x = V.V.pointOrbitRank x) : Test d U ↔ Test d V := by
  let k := 2 * (d+1)
  let S := (origin.joint A U k).V
  let T := (origin.joint A V k).V
  have hh (x : (origin.power A k).X) : S.pointOrbitRank x = T.pointOrbitRank x := by
    unfold S T joint slotList
    rw [←List.ofFn_eq_map,←List.ofFn_eq_map]
    exact point_rank_ofFn hr he (origin.slot_regular A k) x
  have ht : S.data.e = T.data.e := by
    funext Y
    have ha : S.data.a Y = T.data.a Y + 0 := Variation.orbit_shift_of_points (fun x => sub_eq_zero.mpr (hh x)) Y
    exact congrArg (· - sdim Y) (ha.trans (add_zero _))
  change Inputs d S ↔ Inputs d T
  unfold Inputs
  rw [ht]

theorem test_iff_adjoint (d : ℕ) (U : WeightedVariation A.M w) : Test d U ↔ Test d (MovingField.adjoint U) :=
  test_iff_same_rank (V:=MovingField.adjoint U) d U.V.representation_endomorphisms
    (fun x => (U.V.endomorphisms_pointOrbitRank x).symm)

theorem test_iff_plus_fixed (d : ℕ) (U C : WeightedVariation A.M w) (hc : C.V.data.p (whole A.X) = 0) :
    Test d (U.plus C) ↔ Test d U := by
  refine ⟨fun h => h.of_representation (MovingField.left U C),fun h => ?_⟩
  let k := 2 * (d+1)
  let D := origin.power A k
  let z := Classical.arbitrary A.X
  let S := origin.joint A U k
  let K := pullback (D.M.regular_const A.M z) C
  have hs : Matches S U := fun x => ⟨k,x,S.orbitMatch_self x⟩
  have hk : K.V.data.p (whole D.X) = 0 :=
    congrArg (fun n : ℕ => (n:ℤ)) (period_zero_of_fixed_flags K.V _ (fun _ _ _ _ _ _ _ _ => rfl))
  have hm : (S.plus K).V.LocalHodgeRepresentation (origin.joint A (U.plus C) k).V := by
    apply representation_sum
    intro T hT
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hT
    let hf := origin.slot_regular A k i
    have hu : S.V.LocalHodgeRepresentation (pullback hf U).V :=
      (quotient_of_mem (List.mem_map.mpr ⟨i,hi,rfl⟩ : pullback hf U ∈ origin.slotList A U k)).representation
    have hC : K.V.LocalHodgeRepresentation (pullback hf C).V :=
      (C.freeze_quotient_of_period_zero A.smooth hc z).representation.pullback hf
    exact representation_plus hu hC
  exact (h.inputs_fixed hs K hk).representation hm

theorem test_iff_moving (d : ℕ) (U : WeightedVariation A.M w) {z : A.X}
    (D : U.V.MonodromySplit A.smooth z) : Test d U ↔ Test d D.moving.weighted := by
  have hr : U.V.LocalHodgeRepresentation D.joint.V :=
    representation_pair (U.V.endSubsystem_representation A.smooth z D.moving)
      (U.V.endSubsystem_representation A.smooth z D.fixed)
  have he (x : A.X) : U.V.pointOrbitRank x = D.joint.V.pointOrbitRank x := by
    letI := A.M.t1
    rw [←U.V.domain_point,←D.joint.V.domain_point,D.orbit]
  exact (test_iff_same_rank (V:=D.joint) d hr he).trans (test_iff_plus_fixed d D.moving.weighted D.fixed.weighted D.zero)

end
end ZilberPink.Coordinates.ShortPower
