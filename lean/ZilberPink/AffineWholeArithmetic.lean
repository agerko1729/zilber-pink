import ZilberPink.AffineArithmeticOptima
import ZilberPink.FiniteOpenOptima
import ZilberPink.ArithmeticWholeInduction
import ZilberPink.CFArithmeticInputs

/-!
# Testing only the whole smooth affine base over the algebraic numbers
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

/-- This tests source defect, including all possible proper optima in
the whole affine complement. The variation may have fixed parts. -/
def AffineWholeArithmetic : Prop :=
  ∀ (d : ℕ) (p : PrimeChart.Pol d) (hp : p ≠ 0), PrimeChart.ArithmeticProjection.Algebraic p →
    ∀ W : WeightedVariation (AffinePrincipal.obj p hp).M 0, (optima W.V.data.e (inside univ)).Finite

theorem AffineWholeArithmetic.piece (h : AffineWholeArithmetic) {B : ModelObj}
    {d r : ℕ} (G : B.M.CoverProjection d) (ha : PrimeChart.ArithmeticProjection.Algebraic G.p)
    (U : Variation G.sourceModel.M r) (hw : U.weight = 0) :
    (optima U.data.e (inside univ)).Finite := by
  obtain ⟨y⟩ := (inferInstance : Nonempty G.targetModel.X)
  obtain ⟨q,⟨C⟩⟩ := G.project_regular.exists_directImageCharts G.project_cover
    (G.targetModel.M.point y) (G.project_finite y)
  exact G.project_regular.finite_whole_of_induced G.project_cover.isOpenMap G.project_finite
    G.project_surjective C U (h d G.p G.ne_zero ha ⟨_,C.push U,hw⟩)

theorem AffineWholeArithmetic.arithmetic (h : AffineWholeArithmetic) (A : ModelObj)
    (hA : A.M.StableOverAlgebraics) (W : WeightedVariation A.M 0) : W.V.ArithmeticOptimaFinite := by
  apply W.V.arithmeticOptimaFinite_of_pieces hA
  intro Y hY
  rw [← (hA.envelope_eq_iff Y).mpr hY]
  let T := envelopeModel hA Y
  obtain ⟨d,G,hG⟩ := T.stable.exists_coverProjection
  let P := T.toSmoothPiece.refineOpen G.sourcePiece
  refine ⟨P,?_,h.piece G hG.1 (W.V.pullback P.regular) W.weight⟩
  rintro σ _ ⟨x,rfl⟩
  let z : T.obj.X := G.sourcePiece.val x
  have hz : z ∈ G.U := x.property
  exact ⟨⟨T.stable.act σ z,hG.2.2 σ z hz⟩,T.act_val σ z⟩

/-- Arithmetic inputs include the incidence families on powers.
This recovers arbitrary complex inputs. -/
theorem AffineWholeArithmetic.weight_zero (h : AffineWholeArithmetic) (B : ModelObj)
    (hb : B.M.StableOverAlgebraics) (W : WeightedVariation B.M 0) : W.V.FiniteOptima := by
  apply B.finiteOptima_of_arithmetic_powers W hb
  intro D hD U _ m ha
  exact h.arithmetic (D.power B m) (D.power_stable B hD hb m) (D.joint B W m) _ ha

theorem affineArithmeticOptima_iff_whole : AffineArithmeticOptima ↔ AffineWholeArithmetic :=
  ⟨fun h d p hp ha W => h d p hp ha W _ isClosed_univ,
    fun h _ p hp ha W => h.weight_zero _ (AffinePrincipal.stable p ha hp) W⟩
end
end ZilberPink.Coordinates
