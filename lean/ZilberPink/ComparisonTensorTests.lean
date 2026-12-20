import ZilberPink.ComparisonTensorPowers
import ZilberPink.HorizontalJetPowers
import ZilberPink.ABZMoving

/-!
# Height on the initial powers and jets on the moving powers

The moving systems need interior and boundary tests. Their
intrinsic height estimates follow from the marked height
estimates on the initial powers.
-/

namespace ZilberPink.Coordinates.ModelObj

variable (B : ModelObj) {w : ℤ} (V : WeightedVariation B.M w) {z : B.X} (E : V.V.MonodromySplit B.smooth z)

theorem moving_dropJetPowers (hh : ∀ k, (origin.joint B V k).V.HasHeightComparison)
    (ht : ∀ k, let S := origin.power B k
      let W := (origin.joint B E.moving.weighted k).V
      ∀ A, Chow.DefinedOverAlgebraics S.M.chow A → W.HasDropJetPatches A ∧ S.OptimalBoundaryComparison W A) :
    B.DropJetPowers E.moving.weighted := by
  intro k S W A hA
  obtain ⟨hj,hb⟩ := ht k A hA
  exact ⟨hj,(origin.moving_intrinsicEstimate_power B E k (hh k) A).optimalHeightBound,hb⟩

theorem arithmeticJointFinite_of_moving_jets (hB : B.M.StableOverAlgebraics)
    (hh : ∀ k, (origin.joint B V k).V.HasHeightComparison)
    (ht : ∀ k, let S := origin.power B k
      let W := (origin.joint B E.moving.weighted k).V
      ∀ A, Chow.DefinedOverAlgebraics S.M.chow A → W.HasDropJetPatches A ∧ S.OptimalBoundaryComparison W A) :
    B.ArithmeticJointFinite V :=
  (B.arithmeticJointFinite_iff_powers V hB).mpr ((B.ordinaryPowerFinite_iff_moving hB V E).mpr
    ((B.moving_dropJetPowers V E hh ht).finite hB))

end ZilberPink.Coordinates.ModelObj

namespace ZilberPink.Legendre.IsogenyHeight

open Coordinates Factors ModelObj

theorem ellipticSum_jointFinite_of_moving (B : ModelObj) (hB : B.M.StableOverAlgebraics)
    {s : ℕ} {V : Fin s → Variation B.M 2} (h : ∀ i, (V i).IsElliptic)
    {z : B.X} (E : (ellipticSum h).V.MonodromySplit B.smooth z)
    (hc : cubic.V.HasHeightComparison)
    (ht : ∀ k, let S := origin.power B k
      let W := (origin.joint B E.moving.weighted k).V
      ∀ A, Chow.DefinedOverAlgebraics S.M.chow A → W.HasDropJetPatches A ∧ S.OptimalBoundaryComparison W A) :
    B.ArithmeticJointFinite (ellipticSum h) :=
  B.arithmeticJointFinite_of_moving_jets _ E hB
    (ellipticSum_heightComparison_power origin B origin_stable hB h (determinantBound_iff_cube_comparison.mpr hc)) ht

end ZilberPink.Legendre.IsogenyHeight
