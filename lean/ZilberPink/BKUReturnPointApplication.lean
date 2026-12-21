import ZilberPink.BKUReturnLegendre

/-! The mixed power test suffices for the original system. -/

namespace ZilberPink.Coordinates.RankOneProducts

open Set ModelObj WeightedVariation MovingField Legendre.Factors
noncomputable section
variable {A B : ModelObj} (ha : A.M.StableOverAlgebraics) (hb : B.M.StableOverAlgebraics) {w : ℤ}

include ha hb in
private theorem joint_pull {V : WeightedVariation A.M w} {f : B.X → A.X}
    (hf : B.M.RegularInCharts A.M f) (h : A.ArithmeticJointFinite V) :
    B.ArithmeticJointFinite (pullback hf V) := by
  apply (B.arithmeticJointFinite_iff_ofFn _ hb).mpr
  intro D n g hg
  exact D.finiteOptima_ofFn A V (fun i => f ∘ g i) (fun i => hf.comp (hg i)) ha h

variable (L : List (WeightedVariation B.M w))

include hb in
theorem joint_of_withLegendre (h : (B.product line).ArithmeticJointFinite (withLegendre L)) :
    B.ArithmeticJointFinite (sum L) := by
  let A := B.product line
  let ha : A.M.StableOverAlgebraics := B.M.stableOverAlgebraics_segre line.M hb stable_line
  let f := B.M.regular_mk_right line.M (Classical.arbitrary line.X)
  have hf := joint_pull ha hb f h
  have hr : (pullback f (withLegendre L)).V.LocalHodgeRepresentation (sum (L.map adjoint)).V :=
    (right (B := A) (pullback (B.M.regular_snd line.M) ellipticEnd)
      (pullback (B.M.regular_fst line.M) (sum (L.map adjoint)))).pullback f
  exact (joint_adjoint_iff hb L).mpr (B.arithmeticJointFinite_of_representation hb _ _ hr hf)

include hb in
theorem joint_of_legendre_points (hL : ∀ U ∈ L, U.V.data.a (whole B.X) ≤ 1 ∨ U.V.data.p (whole B.X) = 0)
    (h : PointPowers (withLegendre L)) : B.ArithmeticJointFinite (sum L) :=
  joint_of_withLegendre hb L ((withLegendre_iff_pointPowers hb L hL).mpr h)

include hb in
theorem finite_of_legendre_points (hL : ∀ U ∈ L, U.V.data.a (whole B.X) ≤ 1 ∨ U.V.data.p (whole B.X) = 0)
    (h : PointPowers (withLegendre L)) : (sum L).V.FiniteOptima :=
  finite_of_joint hb (joint_of_legendre_points hb L hL h)

end
end ZilberPink.Coordinates.RankOneProducts
