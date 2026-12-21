import ZilberPink.BKUConstantGainPower
import ZilberPink.FrozenOneArithmeticSquare
import ZilberPink.FrozenPowerPeriod
import ZilberPink.AAJMoving
import ZilberPink.PairDropFiniteness

/-!
# Removing the constant allowance on a moving adjoint

Special subvarieties of the external square of the moving
adjoint descend. Hence arithmetic competitors on the external
square of the represented system suffice, regardless of the
orbit dimension of the fixed part.
-/

namespace ZilberPink.Coordinates.ConstantGain

open Set ModelObj WeightedVariation
noncomputable section

variable {B : ModelObj} {w u : ℤ} (V C : WeightedVariation B.M w)
    {W : WeightedVariation B.M u} (hc : C.V.data.p (whole B.X) = 0)
    (h : (V.plus C).V.LocalHodgeRepresentation W.V) (hs : PairDrop.SquareSpecials V)

include hc h hs in
theorem moving_square {z : B.X} (D : W.V.MonodromySplit B.smooth z) :
    PairDrop.SquareSpecials D.moving.weighted := by
  let A := B.product B
  let f := B.M.regular_fst B.M
  let g := B.M.regular_snd B.M
  let U := (pullback g V).plus (pullback f V)
  let K := pullback (A.M.regular_const B.M z) C
  let M := D.moving.weighted
  let T := (pullback g M).plus (pullback f M)
  have hp : K.V.data.p (whole A.X) = 0 :=
    congrArg (fun n : ℕ => (n:ℤ)) (period_zero_of_fixed_flags K.V _ (fun _ _ _ _ _ _ _ _ => rfl))
  have hr : (V.plus C).V.LocalHodgeRepresentation M.V :=
    h.trans (W.V.endSubsystem_representation B.smooth z D.moving)
  have hf : K.V.LocalHodgeRepresentation (pullback f C).V :=
    (C.freeze_quotient_of_period_zero B.smooth hc z).representation.pullback f
  have hg : K.V.LocalHodgeRepresentation (pullback g C).V :=
    (C.freeze_quotient_of_period_zero B.smooth hc z).representation.pullback g
  have hl : (U.plus K).V.LocalHodgeRepresentation (pullback g M).V := by
    have hv : U.V.LocalHodgeRepresentation (pullback g V).V :=
      MovingField.left (B:=A) (pullback g V) (pullback f V)
    exact (representation_plus hv hg).trans (hr.pullback g)
  have hj : (U.plus K).V.LocalHodgeRepresentation (pullback f M).V := by
    have hv : U.V.LocalHodgeRepresentation (pullback f V).V :=
      MovingField.right (B:=A) (pullback g V) (pullback f V)
    exact (representation_plus hv hf).trans (hr.pullback f)
  have ht : (U.plus K).V.LocalHodgeRepresentation T.V := representation_pair hl hj
  have hm : T.V.FullMonodromyLie A.smooth (⟨z,z⟩ : A.X) :=
    M.V.productSum_fullMonodromyLie M.V rfl D.fullLie D.fullLie _
  exact MovingField.arithmeticSpecials (B:=A) U K T.weight hm hp ht hs

include hc h hs in
theorem finiteOptima_of_square (hb : B.M.StableOverAlgebraics)
    (hf : CMSweep.ArithmeticCompetitors (S:=B.product B) (W.V.productSum W.V rfl)) : W.V.FiniteOptima := by
  let z := Classical.arbitrary B.X
  obtain ⟨D⟩ := W.V.exists_monodromySplit_smooth B.smooth z
  apply FrozenOne.moving_square W D
  let M := D.moving.weighted
  have hr : W.V.LocalHodgeRepresentation M.V := W.V.endSubsystem_representation B.smooth z D.moving
  let a := B.M.regular_fst B.M
  let b := B.M.regular_snd B.M
  have ht : (W.V.productSum W.V rfl).LocalHodgeRepresentation (M.V.productSum M.V rfl) :=
    representation_plus (U:=pullback b W) (W:=pullback a W) (U':=pullback b M) (W':=pullback a M)
      (hr.pullback b) (hr.pullback a)
  have ha : (B.product B).M.StableOverAlgebraics := B.M.stableOverAlgebraics_segre B.M hb hb
  exact ((moving_square V C hc h hs D).finiteOptima_iff_arithmetic_drops ha).mpr
    ((CMSweep.arithmeticCompetitors_iff ha _).mp (hf.representation ht))

include hc h hs in
/-- No representation of V by W is required. -/
theorem powers_iff (hb : B.M.StableOverAlgebraics) :
    B.ArithmeticJointFinite W ↔ PairDrop.ArithmeticPowers W := by
  constructor
  · intro hi n
    have hh := hi.joint hb origin_stable n
    apply (CMSweep.arithmeticCompetitors_iff (origin.power_stable B origin_stable hb n) _).mpr
    exact fun Y _ => (Variation.boundsDrops_of_finite (hh _ Y.isClosed)).arithmetic
  intro hf
  let z := Classical.arbitrary B.X
  obtain ⟨D⟩ := W.V.exists_monodromySplit_smooth B.smooth z
  let M := D.moving.weighted
  apply (B.arithmeticJointFinite_iff_moving hb W D).mpr
  apply (PairDrop.powers_iff M hb (moving_square V C hc h hs D)).mpr
  intro n
  have hr : W.V.LocalHodgeRepresentation M.V := W.V.endSubsystem_representation B.smooth z D.moving
  have ht := representation_ofFn hr (origin.slot_regular B n)
  rw [List.ofFn_eq_map,List.ofFn_eq_map] at ht
  exact (hf n).representation ht

end
end ZilberPink.Coordinates.ConstantGain
