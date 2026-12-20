import ZilberPink.PointRealizationQuotient
import ZilberPink.PointRealizationRestriction
import ZilberPink.PointRealizationLoop

/-!
# Removing fixed factors from the arithmetic target

A loop realization of a moving adjoint gives a local
representation from the moving adjoint of the target,
even if the realizing map into that target is not dominant.
-/

namespace ZilberPink.Coordinates

open Set
noncomputable section

namespace Variation.MovingLoopRealization

variable {A : ModelObj} {r : ℕ} {V : Variation A.M r} (R : V.MovingLoopRealization A.smooth)
    {w : R.B.X} (E : R.W.V.MonodromySplit R.B.smooth w)

theorem moving_representation :
    (E.moving.variation.pullback R.regular).LocalHodgeRepresentation
      (R.D.moving.variation.pullback R.map) := by
  let U := R.W.V.pullback R.regular
  let W := R.D.moving.variation
  let P := W.pullback R.map
  obtain ⟨T⟩ := U.exists_monodromySplit_smooth R.C.smooth R.z
  obtain ⟨D⟩ := P.exists_monodromySplit_smooth R.C.smooth R.z
  obtain ⟨H⟩ := W.exists_monodromySplit_smooth A.smooth (R.f R.z)
  have hP : P.FullMonodromyLie R.C.smooth R.z :=
    (W.pullback_fullMonodromyLie_iff R.map A.smooth R.C.smooth R.onto R.covering R.fibers R.z).mpr R.D.fullLie
  have ht := (E.moving_pullback_subobject T).quotient.representation
  have hd := (R.loops.moving_quotient_of_full R.W.weight hP T D).representation
  have hr := (H.moving_pullback_representations D R.covering R.fibers).1
  exact ht.trans (hd.trans (hr.trans ((R.D.moving_representation H).pullback R.map)))

end Variation.MovingLoopRealization

namespace WeightedVariation

variable {A : ModelObj} (V : WeightedVariation A.M 0) {z : A.X}
    (h : V.V.FullMonodromyLie A.smooth z) (R : V.V.MovingLoopRealization A.smooth)

include h in
theorem moving_matches_of_loopRealization {w : R.B.X} (E : R.W.V.MonodromySplit R.B.smooth w)
    (x : A.X) : ∃ y, V.OrbitMatch E.moving.weighted x y := by
  obtain ⟨t,rfl⟩ := R.onto x
  let T := R.D.moving.weighted
  let W := E.moving.weighted
  have hr : V.V.LocalHodgeRepresentation T.V := V.V.endSubsystem_representation A.smooth _ R.D.moving
  have he : V.V.pointOrbitRank (R.f t) = T.V.pointOrbitRank (R.f t) := by
    letI := A.M.t1
    rw [← V.V.domain_point,← T.V.domain_point]
    exact congrFun ((h.at_point _).moving_orbit R.D).symm _
  exact ⟨R.j t,(V.orbitMatch_iff_of_representation W hr he (R.j t)).mpr
    (T.orbitMatch_of_pullbacks W (R.moving_representation E) t)⟩

include h R in
theorem exists_full_target_of_loopRealization :
    ∃ (W : WeightedVariation R.B.M 0) (y : R.B.X), W.V.FullMonodromyLie R.B.smooth y ∧
      ∀ x, ∃ u, V.OrbitMatch W x u := by
  let y := R.j R.z
  obtain ⟨E⟩ := R.W.V.exists_monodromySplit_smooth R.B.smooth y
  exact ⟨E.moving.weighted,y,E.fullLie,V.moving_matches_of_loopRealization h R E⟩

end WeightedVariation
end
end ZilberPink.Coordinates
