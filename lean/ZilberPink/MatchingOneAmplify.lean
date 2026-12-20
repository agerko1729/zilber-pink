import ZilberPink.MatchingOneProjection
import ZilberPink.JointDominanceMinimal

/-!
# Two simultaneous matches from one point of a moving adjoint

Monodromy of the sum need not be a product. The two
projections individually surject on the respective Lie
algebras, which suffices for the comparison.
-/

namespace ZilberPink.Coordinates.WeightedVariation

open Function Set HodgeSum
noncomputable section

variable {A : ModelObj} (V W : WeightedVariation A.M 0) (z : A.X)

theorem exists_joint_match_test (hd : sdim (whole A.X) = 1)
    (hV : V.V.FullMonodromyLie A.smooth z) (hW : W.V.FullMonodromyLie A.smooth z)
    (ha : 1 < V.V.data.a (whole A.X)) :
    ∃ J : WeightedVariation A.M 0, J.V.FullMonodromyLie A.smooth z ∧
      4 ≤ J.r ∧ (∀ x, J.V.monodromyDimension x = J.r) ∧
      J.V.data.p (whole A.X) = 1 ∧ 1 < J.V.data.a (whole A.X) ∧
      J.arithmeticFullMatches ⊆ V.arithmeticFullMatches ∩ W.arithmeticFullMatches := by
  let U := V.plus W
  have hw := V.weight.trans W.weight.symm
  have hl : U.V.LoopMap V.V z (projLeft V.r W.r).l := by
    intro γ
    rw [show (U.V.transportChange γ).l = _ from V.V.directSum_transport W.V hw γ]
    exact (projLeft _ _).l_eq (project_left _ _)
  have hr : U.V.LoopMap W.V z (projRight V.r W.r).l := by
    intro γ
    rw [show (U.V.transportChange γ).l = _ from V.V.directSum_transport W.V hw γ]
    exact (projRight _ _).l_eq (project_right _ _)
  obtain ⟨D⟩ := U.V.exists_monodromySplit_smooth A.smooth z
  let J := D.moving.weighted
  have hv := U.moving_match_projects V D hV hl
  have ht := U.moving_match_projects W D hW hr
  have hJ : 1 < J.V.data.a (whole A.X) := ha.trans_le hv.1
  have hn : 4 ≤ J.r := by
    by_contra! hn
    exact not_le_of_gt hJ (J.V.domain_le_one_low_rank (by omega) _)
  have hm : ∀ x, J.V.monodromyDimension x = J.r := D.moving_rank_at
  have hp : J.V.data.p (whole A.X) ≠ 0 := by
    intro he
    have hh := J.V.monodromyDimension_zero_of_period_zero z he
    rw [hm] at hh
    omega
  have hz : 0 ≤ J.V.data.p (whole A.X) := Int.natCast_nonneg _
  have hu := J.V.period_le_sdim (whole A.X)
  exact ⟨J,D.fullLie,hn,hm,by omega,hJ,subset_inter hv.2 ht.2⟩

end
end ZilberPink.Coordinates.WeightedVariation
