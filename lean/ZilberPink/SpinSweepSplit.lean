import ZilberPink.SpinSweepFactors
import ZilberPink.SlopeMonodromyDimension
import ZilberPink.ENPeriod

/-! Splitting a list while retaining its simultaneous point orbit ranks. -/

namespace ZilberPink.Coordinates.SpinSweep

open Set WeightedVariation
noncomputable section
variable {B : ModelObj} {w : ℤ}

open MovingField

private theorem shuffle (A C U D : WeightedVariation B.M 0) :
    ((A.plus C).plus (U.plus D)).V.LocalHodgeRepresentation ((A.plus U).plus (C.plus D)).V := by
  have hl := left (A.plus C) (U.plus D)
  have hr := right (A.plus C) (U.plus D)
  exact representation_pair (representation_pair (hl.trans (left A C)) (hr.trans (left U D)))
    (representation_pair (hl.trans (right A C)) (hr.trans (right U D)))

private theorem interchange (C U D : WeightedVariation B.M 0) :
    (C.plus (U.plus D)).V.LocalHodgeRepresentation (U.plus (C.plus D)).V := by
  have hl := left C (U.plus D)
  have hr := right C (U.plus D)
  exact representation_pair (hr.trans (left U D)) (representation_pair hl (hr.trans (right U D)))

private theorem plus_zero (C D : WeightedVariation B.M 0)
    (hC : C.V.data.p (whole B.X) = 0) (hD : D.V.data.p (whole B.X) = 0) :
    (C.plus D).V.data.p (whole B.X) = 0 := by
  rw [←JointGrowth.slope_zero_iff,JointGrowth.slope_plus_fixed C D hD (whole B.X).isIrreducible.1]
  exact (JointGrowth.slope_zero_iff C _).mpr hC

theorem separate (L : List (WeightedVariation B.M w)) (h : ∀ U ∈ L, SmallMoving U) :
    ∃ (K : List (WeightedVariation B.M 0)) (C : WeightedVariation B.M 0),
      (∀ A ∈ K, Ternary A) ∧ C.V.data.p (whole B.X) = 0 ∧ Preserves (sum L) ((sum K).plus C) := by
  induction L with
  | nil =>
    let U := empty B.M 0
    have hp : (empty B.M w).V.LocalHodgeRepresentation U.V := representation_empty _ _
    exact ⟨[],U,by simp,rfl,Preserves.of_both (representation_pair hp hp) (representation_empty _ _)⟩
  | cons W L ih =>
    obtain ⟨K,D,hK,hD,hL⟩ := ih fun U hU => h U (List.mem_cons_of_mem _ hU)
    by_cases hp : W.V.data.p (whole B.X) = 0
    · let C := adjoint W
      have hW : Preserves W C :=
        ⟨W.V.representation_endomorphisms,fun Y => (W.V.endomorphisms_orbit Y).symm⟩
      have hC : C.V.data.p (whole B.X) = 0 := (W.V.endomorphisms_period _).trans hp
      exact ⟨K,C.plus D,hK,plus_zero C D hC hD,
        (hW.plus hL).trans (Preserves.of_both (interchange C (sum K) D) (interchange (sum K) C D))⟩
    have hw : 0 < W.V.data.p (whole B.X) := lt_of_le_of_ne (Int.natCast_nonneg _) (Ne.symm hp)
    obtain ⟨z,G,hG⟩ := (h W (List.mem_cons_self ..)).exists_split hw
    let A := G.moving.weighted
    let C := G.fixed.weighted
    refine ⟨A::K,C.plus D,by simp only [List.forall_mem_cons];exact ⟨hG,hK⟩,plus_zero C D G.zero hD,?_⟩
    exact ((Preserves.joint G).plus hL).trans
      (Preserves.of_both (shuffle A C (sum K) D) (shuffle A (sum K) C D))

end
end ZilberPink.Coordinates.SpinSweep
