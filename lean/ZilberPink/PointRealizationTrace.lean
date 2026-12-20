import ZilberPink.PointRealizationLoop

/-!
# Matching a full target depends only on its loop character

Full monodromy is imposed on the two targets. The source
need have neither full monodromy nor a prescribed character.
-/

namespace ZilberPink.Coordinates.WeightedVariation

open Set
noncomputable section

variable {A B : ModelObj} {w : ℤ} (V : WeightedVariation A.M w) (W : WeightedVariation B.M w)

theorem orbitMatch_iff_of_target {U : WeightedVariation B.M w}
    (h : W.V.LocalHodgeRepresentation U.V) {y : B.X} (he : W.V.pointOrbitRank y = U.V.pointOrbitRank y)
    (x : A.X) : V.OrbitMatch W x y ↔ V.OrbitMatch U x y := by
  let D := A.product B
  let hg : D.M.RegularInCharts B.M ProjectiveModel.Product.snd := A.M.regular_snd B.M
  let P : WeightedVariation D.M w := pullback (A.M.regular_fst B.M) V
  let t : D.X := ⟨x,y⟩
  have hh : (V.externalPair W).V.pointOrbitRank t = (V.externalPair U).V.pointOrbitRank t :=
    point_rank_plus_of_representation (U := P) (V := pullback hg W) (A := P) (B := pullback hg U)
      (.refl _) (h.pullback hg) t rfl he
  exact iff_of_eq (congrArg₂ Eq hh he)

theorem orbitMatch_iff_of_full_trace (P : WeightedVariation A.M 0) (U T : WeightedVariation B.M 0)
    {z : B.X} (hU : U.V.FullMonodromyLie B.smooth z) (hT : T.V.FullMonodromyLie B.smooth z)
    (h : U.V.EqualLoopTraces T.V) (x : A.X) (y : B.X) :
    P.OrbitMatch U x y ↔ P.OrbitMatch T x y := by
  letI := B.M.t1
  obtain ⟨D⟩ := T.V.exists_monodromySplit_smooth B.smooth z
  let R := D.moving.weighted
  obtain ⟨F,hF⟩ := U.V.exists_loopMap_of_trace T.V z B.smooth (h z)
  have hw := U.weight.trans T.weight.symm
  have hu : U.V.LocalHodgeRepresentation R.V := hF.moving_representation hw D
  have ht : T.V.LocalHodgeRepresentation R.V := T.V.endSubsystem_representation B.smooth _ D.moving
  have et : T.V.pointOrbitRank y = R.V.pointOrbitRank y := by
    rw [← T.V.domain_point,← R.V.domain_point]
    exact congrFun (hT.moving_orbit D).symm _
  have eu : U.V.pointOrbitRank y = T.V.pointOrbitRank y := by
    rw [← U.V.domain_point,← T.V.domain_point,h.orbit_eq_of_full hw hU hT]
  exact (P.orbitMatch_iff_of_target U hu (eu.trans et) x).trans (P.orbitMatch_iff_of_target T ht et x).symm

end
end ZilberPink.Coordinates.WeightedVariation
