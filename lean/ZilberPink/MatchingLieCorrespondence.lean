import ZilberPink.MatchingLieDominant
import ZilberPink.MatchingLieJoint

/-!
# Removing fixed factors on a dominant correspondence

The projection onto the full source is dominant. The other
projection is arbitrary. A moving part formed after pullback
embeds in the pullback of the original moving part.
-/

namespace ZilberPink.Coordinates.WeightedVariation

open Function Set

variable {A B C : ModelObj} (V : WeightedVariation A.M 0) (W : WeightedVariation B.M 0)
    {f : C.X → A.X} {g : C.X → B.X} (hf : C.M.RegularInCharts A.M f) (hg : C.M.RegularInCharts B.M g)
    {z : A.X} {y : B.X} (hV : V.V.FullMonodromyLie A.smooth z) (E : W.V.MonodromySplit B.smooth y)

include hV in
theorem exists_moving_comparison (hd : DenseRange f) (hm : ∀ t, V.OrbitMatch W (f t) (g t)) :
    ∃ (o : C.X) (P : (V.V.pullback hf).MonodromySplit C.smooth o),
      (E.moving.variation.pullback hg).LocalHodgeRepresentation P.moving.variation := by
  let U := pullback hf V
  let T := pullback hg W
  let u := Classical.arbitrary C.X
  have hU : U.V.FullMonodromyLie C.smooth u :=
    (V.V.pullback_fullMonodromyLie_iff_of_dense hf hd u).mpr (hV.at_point _)
  obtain ⟨o,P,Q,h⟩ := U.exists_moving_representation_of_matches T hU hm
  exact ⟨o,P,(E.moving_pullback_subobject Q).quotient.representation.trans h⟩

include hV hf hg in
theorem moving_matches_of_correspondence (hd : DenseRange f) (hm : ∀ t, V.OrbitMatch W (f t) (g t))
    (t : C.X) : V.OrbitMatch E.moving.weighted (f t) (g t) := by
  obtain ⟨o,P,ht⟩ := V.exists_moving_comparison W hf hg hV E hd hm
  let U := pullback hf V
  let R := P.moving.weighted
  let S := E.moving.weighted
  have hU : U.V.FullMonodromyLie C.smooth o :=
    (V.V.pullback_fullMonodromyLie_iff_of_dense hf hd o).mpr (hV.at_point _)
  have hh : R.OrbitMatch S t (g t) := by
    obtain ⟨φ,hφ⟩ := ht.preferred t
    exact R.orbitMatch_of_representation S hφ.self.2.2.1 hφ.self.2.2.2
  have hu : U.V.LocalHodgeRepresentation R.V := U.V.endSubsystem_representation C.smooth o P.moving
  have he : U.V.pointOrbitRank t = R.V.pointOrbitRank t := by
    letI := C.M.t1
    rw [← U.V.domain_point,← R.V.domain_point]
    exact congrFun (hU.moving_orbit P).symm _
  exact (U.orbitMatch_iff_of_representation S hu he (g t)).mpr hh

end ZilberPink.Coordinates.WeightedVariation
