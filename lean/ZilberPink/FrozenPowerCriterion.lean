import ZilberPink.FrozenPowerPairs
import ZilberPink.FrozenPowerInvariant
import ZilberPink.PointExcessRational
import ZilberPink.PeriodMovingCover

/-! Testing a short power by a pair of fibers of a generically immersive moving variation. -/

namespace ZilberPink.Coordinates.ShortPower

open Set Function ModelObj WeightedVariation
noncomputable section

variable {A B : ModelObj} {w : ℤ} {d : ℕ}


def ImmersivePairs (d : ℕ) (W : WeightedVariation B.M 0) : Prop :=
  ∀ (A : ModelObj) (V : WeightedVariation A.M 0), PointExcess.HasMonodromyRanks V →
    4 ≤ V.r → 0 < sdim (whole A.X) → sdim (whole A.X) ≤ d → V.V.data.p (whole A.X) = sdim (whole A.X) →
      Matches V W → DensePairs V

variable {W : WeightedVariation B.M 0} {V : WeightedVariation A.M 0}

theorem ImmersivePairs.all (h : ImmersivePairs d W) (hr : PointExcess.HasMonodromyRanks V)
    (hd : sdim (whole A.X) ≤ d) (hp : V.V.data.p (whole A.X) = sdim (whole A.X)) (hm : Matches V W) :
    DensePairs V := by
  by_cases hn : 0 < sdim (whole A.X)
  · by_cases hk : 4 ≤ V.r
    · exact h A V hr hk hn hd hp hm
    exact densePairs_of_small_domain V ((V.V.domain_le_one_low_rank (by omega) _).trans (by omega))
  obtain ⟨z,hz,_⟩ := hr
  have hp' : V.V.data.p (whole A.X) = 0 := hp.trans (le_antisymm (le_of_not_gt hn) (Int.natCast_nonneg _))
  have hs : JointGrowth.slope V univ = 0 := (JointGrowth.slope_zero_iff V _).mpr hp'
  rw [JointGrowth.slope_eq_of_full V hz] at hs
  exact densePairs_of_small_domain V (by omega)

theorem test_iff_immersive_pairs (d : ℕ) (W : WeightedVariation B.M 0) : Test d W ↔ ImmersivePairs d W := by
  constructor
  · intro h C V ⟨z,hz,_⟩ _ _ hd hp hm
    apply (densePairs_iff_frozen V hz).mpr
    intro x
    have hf := h.finite_frozenPair (hp.trans_le hd) hm x
    exact ((V.V.frozenPair x).openOrbitBound_of_numerical_nondense C.smooth
      ((V.V.frozenPair x).numerical_nondense_of_finiteOptima hf)).points
  intro h
  let k := 2 * (d+1)
  let T := origin.joint B W k
  apply inputs_of_immersive_points (V:=T.V)
  intro C f hf hd hp
  let U := pullback hf T
  let z := Classical.arbitrary C.X
  obtain ⟨D⟩ := U.V.exists_monodromySplit_smooth C.smooth z
  let R := D.moving.weighted
  have hm : Matches R W := by
    intro x
    obtain ⟨φ,hφ⟩ := (U.V.endSubsystem_representation C.smooth z D.moving).preferred x
    exact ⟨k,f x,R.orbitMatch_of_representation T hφ.self.2.2.1 hφ.self.2.2.2⟩
  have hr : PointExcess.HasMonodromyRanks R := ⟨z,D.fullLie,D.moving_rank_at,D.noMonodromyInvariants⟩
  have ht := h.all hr hd ((congrFun D.moving_period _).trans hp) hm
  have hj : D.joint.V.OpenPointBound := point_bound_of_pairs R D.fixed.weighted D.zero
    ((densePairs_iff_frozen R D.fullLie).mp ht)
  exact hj.orbit D.orbit

theorem test_iff_adjoint_pairs (d : ℕ) (T : WeightedVariation B.M w) :
    Test d T ↔ ImmersivePairs d (MovingField.adjoint T) :=
  (test_iff_adjoint d T).trans (test_iff_immersive_pairs d _)

theorem test_iff_moving_pairs (d : ℕ) (T : WeightedVariation B.M w) {z : B.X} (D : T.V.MonodromySplit B.smooth z) :
    Test d T ↔ ImmersivePairs d D.moving.weighted :=
  (test_iff_moving d T D).trans (test_iff_immersive_pairs d _)

end
end ZilberPink.Coordinates.ShortPower
