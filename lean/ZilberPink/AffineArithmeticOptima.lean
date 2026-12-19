import ZilberPink.AffinePrincipalArithmetic
import ZilberPink.ArithmeticProjectionLift
import ZilberPink.TRProjection

/-!
# An affine test for optimal finiteness on bases over the algebraic numbers
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

/-- The hypersurface has algebraic coefficients. The variation and
the closed inputs for its source defect are unrestricted. -/
def AffineArithmeticOptima : Prop :=
  ∀ (d : ℕ) (p : PrimeChart.Pol d) (hp : p ≠ 0), PrimeChart.ArithmeticProjection.Algebraic p →
    ∀ W : WeightedVariation (AffinePrincipal.obj p hp).M 0, W.V.FiniteOptima

theorem AffineArithmeticOptima.piece (h : AffineArithmeticOptima) {B : ModelObj}
    {d r : ℕ} (G : B.M.CoverProjection d) (ha : PrimeChart.ArithmeticProjection.Algebraic G.p)
    (U : Variation G.sourceModel.M r) (hw : U.weight = 0) : U.FiniteOptima := by
  obtain ⟨y⟩ := (inferInstance : Nonempty G.targetModel.X)
  obtain ⟨q,⟨C⟩⟩ := G.project_regular.exists_directImageCharts G.project_cover
    (G.targetModel.M.point y) (G.project_finite y)
  have hh := h d G.p G.ne_zero ha ⟨_,C.push U,hw⟩
  exact (C.quotient U).representation.finiteOptima G.sourceModel.smooth
    (hh.regular_pullback G.project_regular G.targetModel.smooth)

theorem AffineArithmeticOptima.weight_zero (h : AffineArithmeticOptima) (A : ModelObj)
    (hA : A.M.StableOverAlgebraics) (W : WeightedVariation A.M 0) : W.V.FiniteOptima := by
  apply W.V.finiteOptima_of_arithmetic_pieces hA
  intro Y
  let T := envelopeModel hA Y
  obtain ⟨d,G,hG⟩ := T.stable.exists_coverProjection
  let P := T.toSmoothPiece.refineOpen G.sourcePiece
  refine ⟨P,?_,h.piece G hG.1 (W.V.pullback P.regular) W.weight⟩
  rintro σ _ ⟨x,rfl⟩
  let z : T.obj.X := G.sourcePiece.val x
  have hz : z ∈ G.U := x.property
  exact ⟨⟨T.stable.act σ z,hG.2.2 σ z hz⟩,T.act_val σ z⟩
end
end ZilberPink.Coordinates
