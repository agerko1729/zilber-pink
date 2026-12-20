import ZilberPink.MatchingLieTests

/-!
# Projecting a match with the moving adjoint

If a full system is a loop quotient of another system,
any arithmetic match with the moving adjoint of the latter
is a match with the given full system.
-/

namespace ZilberPink.Coordinates.WeightedVariation

open Function Set
noncomputable section

variable {A B : ModelObj} {w : ℤ} {U V : WeightedVariation A.M w} {W : WeightedVariation B.M w}

theorem OrbitMatch.representation {x : A.X} {y : B.X} (hx : U.OrbitMatch W x y)
    (h : U.V.LocalHodgeRepresentation V.V) : V.OrbitMatch W x y := by
  let D := A.product B
  let hf : D.M.RegularInCharts A.M ProjectiveModel.Product.fst := A.M.regular_fst B.M
  let P := pullback hf U
  let R := pullback hf V
  let S : WeightedVariation D.M w := pullback (A.M.regular_snd B.M) W
  letI := D.M.t1
  let z : D.X := ⟨x,y⟩
  have hp : (P.plus S).V.LocalHodgeRepresentation (R.plus S).V :=
    representation_plus (h.pullback hf) (.refl _)
  have hs := (R.V.directSum_quotient_right S.V (R.weight.trans S.weight.symm)).representation
  apply le_antisymm
  · apply le_trans _ hx.le
    exact ((R.plus S).V.domain_point z).ge.trans ((hp.orbit_le (point z)).trans ((P.plus S).V.domain_point z).le)
  exact (S.V.domain_point z).ge.trans ((hs.orbit_le (point z)).trans ((R.plus S).V.domain_point z).le)

variable (J T : WeightedVariation A.M 0) {z : A.X} (D : J.V.MonodromySplit A.smooth z)
    (hT : T.V.FullMonodromyLie A.smooth z) {F : Mat J.r →ₗ[ℂ] Mat T.r} (h : J.V.LoopMap T.V z F)

include hT h in
theorem moving_match_projects :
    T.V.data.a (whole A.X) ≤ D.moving.variation.data.a (whole A.X) ∧
      D.moving.weighted.arithmeticFullMatches ⊆ T.arithmeticFullMatches := by
  obtain ⟨E⟩ := T.V.exists_monodromySplit_smooth A.smooth z
  have hr := (h.moving_quotient_of_full (J.weight.trans T.weight.symm) hT D E).representation
  have he := hT.moving_orbit E
  refine ⟨(congrFun he _).ge.trans (hr.orbit_le _),?_⟩
  rintro x ⟨C,hc,S,y,hy,u,hu⟩
  have hU : E.moving.weighted.OrbitMatch S x u := hu.representation hr
  have ht : T.V.pointOrbitRank x = E.moving.variation.pointOrbitRank x := by
    letI := A.M.t1
    rw [← T.V.domain_point,← E.moving.variation.domain_point]
    exact congrFun he.symm _
  have hs : T.V.LocalHodgeRepresentation E.moving.variation := T.V.endSubsystem_representation A.smooth _ E.moving
  exact ⟨C,hc,S,y,hy,u,(T.orbitMatch_iff_of_representation S (U := E.moving.weighted) hs ht u).mpr hU⟩

end
end ZilberPink.Coordinates.WeightedVariation
