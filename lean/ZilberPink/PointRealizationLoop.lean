import ZilberPink.PointRealizationRepresentation
import ZilberPink.PointRealizationTest
import ZilberPink.AffineArithmeticRealization
import ZilberPink.RationalPowerTraces
import ZilberPink.AAJPair

/-!
# Loop realizations imply pointwise orbit matching

For full monodromy the moving adjoint retains every point
orbit dimension. It also retains joint ranks when an
independently marked target fiber is adjoined.
-/

namespace ZilberPink.Coordinates

open Function Set
noncomputable section

namespace WeightedVariation

variable {A B C : ModelObj} {w : ℤ} (V : WeightedVariation A.M w) (W : WeightedVariation B.M w)

theorem orbitMatch_iff_of_representation {U : WeightedVariation A.M w}
    (h : V.V.LocalHodgeRepresentation U.V) {x : A.X} (he : V.V.pointOrbitRank x = U.V.pointOrbitRank x)
    (y : B.X) : V.OrbitMatch W x y ↔ U.OrbitMatch W x y := by
  let D := A.product B
  let hf : D.M.RegularInCharts A.M ProjectiveModel.Product.fst := A.M.regular_fst B.M
  let Q : WeightedVariation D.M w := pullback (A.M.regular_snd B.M) W
  let t : D.X := ⟨x,y⟩
  have hh : (V.externalPair W).V.pointOrbitRank t = (U.externalPair W).V.pointOrbitRank t :=
    point_rank_plus_of_representation (U := pullback hf V) (V := Q) (A := pullback hf U) (B := Q)
      (h.pullback hf) (.refl _) t he rfl
  exact iff_of_eq (congrArg (· = W.V.pointOrbitRank y) hh)

theorem orbitMatch_of_pullbacks {f : C.X → A.X} {g : C.X → B.X}
    {hf : C.M.RegularInCharts A.M f} {hg : C.M.RegularInCharts B.M g}
    (h : (W.V.pullback hg).LocalHodgeRepresentation (V.V.pullback hf)) (u : C.X) :
    V.OrbitMatch W (f u) (g u) := by
  obtain ⟨φ,hφ⟩ := h.preferred u
  exact V.orbitMatch_of_representation W hφ.self.2.2.1 hφ.self.2.2.2

theorem matches_of_loopRealization (U : WeightedVariation A.M 0)
    {z : A.X} (h : U.V.FullMonodromyLie A.smooth z) (R : U.V.MovingLoopRealization A.smooth)
    (x : A.X) : ∃ y, U.OrbitMatch R.W x y := by
  obtain ⟨t,rfl⟩ := R.onto x
  let T := R.D.moving.weighted
  have hr : U.V.LocalHodgeRepresentation T.V := U.V.endSubsystem_representation A.smooth _ R.D.moving
  have he : U.V.pointOrbitRank (R.f t) = T.V.pointOrbitRank (R.f t) := by
    letI := A.M.t1
    rw [← U.V.domain_point,← T.V.domain_point]
    exact congrFun ((h.at_point _).moving_orbit R.D).symm _
  exact ⟨R.j t,(U.orbitMatch_iff_of_representation R.W hr he (R.j t)).mpr
    (T.orbitMatch_of_pullbacks R.W R.representation t)⟩

end WeightedVariation

theorem ComplexAffineRealizations.matches (h : ComplexAffineRealizations) : ComplexAffineMatches := by
  intro d p hp hb A W z hF hr hm hd he ha
  obtain ⟨R⟩ := h d p hp hb W z hF hr hm hd he ha
  exact ⟨R.B,R.W,R.stable,W.nonmeagre_matches_of_forall R.W (W.matches_of_loopRealization hF R)⟩

end
end ZilberPink.Coordinates
