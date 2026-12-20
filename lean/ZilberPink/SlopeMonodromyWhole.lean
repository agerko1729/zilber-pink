import ZilberPink.SlopeMonodromyRepresentation

/-!
# The asymptotic joint orbit dimension of the moving system

A single fixed summand already represents all its frozen
copies. Its total contribution to a list is bounded
independently of the length.
-/

namespace ZilberPink.Coordinates.JointGrowth

open Set WeightedVariation
noncomputable section
variable {B : ModelObj} {w : ℤ} (W C : WeightedVariation B.M w)

theorem samples_plus_fixed (hp : C.V.data.p (whole B.X) = 0) (L : List B.X) :
    ((samples W L).plus C).V.LocalHodgeRepresentation (samples (W.plus C) L).V := by
  induction L with
  | nil => exact representation_empty _ _
  | cons x L ih =>
    let U := samples W (x :: L)
    have hq : U.V.LocalHodgeRepresentation (W.freeze x).V :=
      ((samples W L).V.directSum_quotient_right (W.freeze x).V
        ((samples W L).weight.trans (W.freeze x).weight.symm)).representation
    have h : (U.plus C).V.LocalHodgeRepresentation ((W.plus C).freeze x).V :=
      representation_plus hq (C.quotient_freeze_of_period_zero B.smooth hp x).representation
    exact representation_pair
      ((representation_plus (add_sample W L x).representation (Variation.LocalHodgeRepresentation.refl C.V)).trans ih) h

theorem slope_plus_fixed (hp : C.V.data.p (whole B.X) = 0) {S : Set B.X} (hs : S.Nonempty) :
    slope (W.plus C) S = slope W S := by
  apply le_antisymm
  · apply slope_le_of_size hs (C.V.data.a (whole B.X))
    intro L _
    rw [← samples_domain (W.plus C) L (whole B.X),← samples_domain W L (whole B.X)]
    exact ((samples_plus_fixed W C hp L).orbit_le _).trans
      ((samples W L).V.directSum_domain_le C.V ((samples W L).weight.trans C.weight.symm) _)
  exact slope_le_of_representation (W.V.directSum_quotient_left C.V (W.weight.trans C.weight.symm)).representation hs

variable {z : B.X} (D : W.V.MonodromySplit B.smooth z)

theorem slope_moving {S : Set B.X} (hs : S.Nonempty) : slope W S = slope D.moving.weighted S := by
  have hm := W.V.endSubsystem_representation B.smooth z D.moving
  have hc := W.V.endSubsystem_representation B.smooth z D.fixed
  have hj : W.V.LocalHodgeRepresentation D.joint.V := representation_pair hm hc
  have ha (x : B.X) : W.V.pointOrbitRank x = D.joint.V.pointOrbitRank x := by
    rw [← W.V.domain_point x,← D.joint.V.domain_point x,D.orbit]
  have he : slope W S = slope D.joint S :=
    slope_eq_of_size hs (fun L _ => size_of_representation hj ha L)
  exact he.trans (slope_plus_fixed D.moving.weighted D.fixed.weighted D.zero hs)

theorem slope_whole : slope W univ = D.moving.variation.data.a (whole B.X) :=
  (slope_moving W D univ_nonempty).trans (slope_eq_of_full _ D.fullLie)

end
end ZilberPink.Coordinates.JointGrowth
