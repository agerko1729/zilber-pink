import ZilberPink.ComparisonInverseLie

/-!
# Height tests at full monodromy on external powers
-/

namespace ZilberPink.Coordinates.ModelObj

open Set WeightedVariation
noncomputable section

variable {D S : ModelObj} {v w : ℤ} {V : WeightedVariation S.M v} {W : WeightedVariation S.M w} {z : S.X}

theorem joint_monodromyDimension (D S : ModelObj) (W : WeightedVariation S.M w) (z : S.X) (k : ℕ)
    (x : (D.power S k).X) : (D.joint S W k).V.monodromyDimension x = k * W.V.monodromyDimension z := by
  induction k with
  | zero =>
    rw [zero_mul]
    change (emptyVariation D.M w).monodromyDimension x = 0
    apply Submodule.finrank_eq_zero.mpr
    apply bot_unique
    exact fun X _ => Subsingleton.elim X 0
  | succ k ih =>
    obtain ⟨E⟩ := W.V.exists_monodromySplit_smooth S.smooth z
    rw [joint_succ]
    let J := D.joint S W k
    change (J.V.productSum W.V (W.weight.trans J.weight.symm)).monodromyDimension x = _
    rw [Variation.productSum_monodromyDimension,show J.V.monodromyDimension x.fst = _ from ih x.fst,
      E.rank_at x.snd,E.rank_at z,Nat.succ_mul,add_comm]

theorem joint_group_dimension (D S : ModelObj) (W : WeightedVariation S.M w) {z : S.X}
    (h : W.V.FullMonodromyLie S.smooth z) (k : ℕ) :
    (D.joint S W k).V.data.g (whole (D.power S k).X) = k * W.V.data.g (whole S.X) := by
  let x := Classical.arbitrary (D.power S k).X
  rw [(D.joint_fullMonodromyLie S W h k x).group_dimension x,D.joint_monodromyDimension S W z k x,h.group_dimension z]

theorem heightPowers_iff_of_full (h : V.V.LocalHodgeRepresentation W.V) (hS : S.M.StableOverAlgebraics)
    (hv : V.V.FullMonodromyLie S.smooth z) (hw : W.V.FullMonodromyLie S.smooth z)
    (hd : V.V.data.g (whole S.X) = W.V.data.g (whole S.X)) : S.HeightPowers V ↔ S.HeightPowers W := by
  apply forall_congr'
  intro k
  have ht := WeightedVariation.representation_ofFn h (origin.slot_regular S k)
  rw [List.ofFn_eq_map,List.ofFn_eq_map] at ht
  change (origin.joint S V k).V.LocalHodgeRepresentation (origin.joint S W k).V at ht
  apply ht.heightComparison_iff (origin.power_stable S origin_stable hS k)
  rw [origin.joint_group_dimension S V hv,origin.joint_group_dimension S W hw,hd]

theorem heightPowers_iff_moving (hS : S.M.StableOverAlgebraics) (h : W.V.FullMonodromyLie S.smooth z)
    (E : W.V.MonodromySplit S.smooth z) : S.HeightPowers W ↔ S.HeightPowers E.moving.weighted := by
  apply heightPowers_iff_of_full (W:=E.moving.weighted) (W.V.endSubsystem_representation S.smooth z E.moving) hS h E.fullLie
  change W.V.data.g (whole S.X) = E.moving.variation.data.g (whole S.X)
  rw [h.group_dimension z,E.fullLie.group_dimension z,E.rank_at,E.moving_rank_at]

theorem HeightPowers.of_loopMap (hv : S.HeightPowers V) (hS : S.M.StableOverAlgebraics)
    (hw : W.V.FullMonodromyLie S.smooth z) {F : Mat V.r →ₗ[ℂ] Mat W.r} (h : V.V.LoopMap W.V z F) :
    S.HeightPowers W := by
  obtain ⟨E⟩ := W.V.exists_monodromySplit_smooth S.smooth z
  exact (heightPowers_iff_moving hS hw E).mpr (hv.end_quotient hS (h.end_quotient E))

theorem HeightPowers.of_trace (hv : S.HeightPowers V) (hS : S.M.StableOverAlgebraics)
    (hw : W.V.FullMonodromyLie S.smooth z) (h : V.V.EqualLoopTraces W.V) : S.HeightPowers W := by
  obtain ⟨F,hF⟩ := V.V.exists_loopMap_of_trace W.V z S.smooth (h z)
  exact hv.of_loopMap hS hw hF

end
end ZilberPink.Coordinates.ModelObj
