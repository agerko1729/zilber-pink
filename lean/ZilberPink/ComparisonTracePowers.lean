import ZilberPink.ComparisonTraceQuotient
import ZilberPink.ComparisonTraceEnd
import ZilberPink.ComparisonTensorTests

/-!
# Measuring the moving powers with another system

A linear map relating loop matrices suffices for using
height comparison on another variation. This does not compare the constant
summands of the two Hodge systems.
-/

namespace ZilberPink.Coordinates.ModelObj

variable (D B : ModelObj) {v w : ℤ} (V : WeightedVariation B.M v) (W : WeightedVariation B.M w)
    {z : B.X} (E : W.V.MonodromySplit B.smooth z)

variable {F : Mat V.r →ₗ[ℂ] Mat W.r}

theorem arithmeticJointFinite_of_loopMap (hB : B.M.StableOverAlgebraics)
    (h : V.V.LoopMap W.V z F) (hf : B.ArithmeticJointFinite V) : B.ArithmeticJointFinite W := by
  obtain ⟨S⟩ := W.V.exists_monodromySplit_smooth B.smooth z
  apply (B.arithmeticJointFinite_iff_moving hB W S).mpr
  apply B.arithmeticJointFinite_of_representation hB V S.moving.weighted _ hf
  exact V.V.representation_endomorphisms.trans (h.end_quotient S).representation

theorem moving_intrinsicEstimate_of_loopMap (h : V.V.LoopMap W.V z F) (k : ℕ)
    (hv : (D.joint B V k).V.HasHeightComparison) (A : Set (D.power B k).X) :
    (D.joint B E.moving.weighted k).V.HasIntrinsicEstimate A := by
  let hs := (D.power B k).smooth
  have hq := D.end_quotient_joint B (V:=V) (W:=E.moving.weighted) (h.end_quotient E) k
  obtain ⟨d,hd⟩ := hq.arithmetic_height hs (hv.endomorphisms hs)
  exact ((D.joint B E.moving.weighted k).V.hasIntrinsicEstimate_iff_polynomial A).mpr ⟨d,fun Z _ hZ => hd Z hZ⟩

theorem moving_intrinsicEstimate_of_traces (h : V.V.EqualLoopTraces W.V) (k : ℕ)
    (hv : (D.joint B V k).V.HasHeightComparison) (A : Set (D.power B k).X) :
    (D.joint B E.moving.weighted k).V.HasIntrinsicEstimate A := by
  obtain ⟨F,hF⟩ := V.V.exists_loopMap_of_trace W.V z B.smooth (h z)
  exact D.moving_intrinsicEstimate_of_loopMap B V W E hF k hv A

theorem arithmeticJointFinite_of_loopMap_and_moving_jets (hB : B.M.StableOverAlgebraics) (h : V.V.LoopMap W.V z F)
    (hh : ∀ k, (origin.joint B V k).V.HasHeightComparison)
    (ht : ∀ k, let S := origin.power B k
      let U := (origin.joint B E.moving.weighted k).V
      ∀ A, Chow.DefinedOverAlgebraics S.M.chow A → U.HasDropJetPatches A ∧ S.OptimalBoundaryComparison U A) :
    B.ArithmeticJointFinite W := by
  have hj : B.DropJetPowers E.moving.weighted := by
    intro k S U A hA
    obtain ⟨ha,hb⟩ := ht k A hA
    exact ⟨ha,(origin.moving_intrinsicEstimate_of_loopMap B V W E h k (hh k) A).optimalHeightBound,hb⟩
  exact (B.arithmeticJointFinite_iff_powers W hB).mpr ((B.ordinaryPowerFinite_iff_moving hB W E).mpr (hj.finite hB))

end ZilberPink.Coordinates.ModelObj
