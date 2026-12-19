import ZilberPink.AffineWholeArithmetic
import ZilberPink.AffineProjectionMultiple

/-!
# Removing the field of coefficients from the test on the whole affine base
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open AffinePrincipal

/-- Only the base is defined over the rationals. Neither the local system
nor any of its Hodge filtrations needs a model over the rationals. -/
def RationalWholeTest : Prop :=
  ∀ (d : ℕ) (q : RationalPolynomial d) (hq : q ≠ 0)
    (W : WeightedVariation (obj (rationalMap d q) (rationalMap_ne hq)).M 0),
    (optima W.V.data.e (inside univ)).Finite

theorem RationalWholeTest.arithmetic (h : RationalWholeTest) (A : ModelObj)
    (hA : A.M.StableOverAlgebraics) (W : WeightedVariation A.M 0) : W.V.ArithmeticOptimaFinite := by
  apply W.V.arithmeticOptimaFinite_of_pieces hA
  intro Y hY
  rw [← (hA.envelope_eq_iff Y).mpr hY]
  let T := envelopeModel hA Y
  obtain ⟨d,F,hF⟩ := T.stable.exists_coverProjection
  obtain ⟨p,hp,hd⟩ := rational_multiple F.p F.ne_zero hF.1
  let G := F.refineTo (rationalMap_ne hp) hd
  have hG : G.Arithmetic T.stable := F.arithmetic_refineTo _ _ hF (rationalMap_algebraic p)
  let P := T.toSmoothPiece.refineOpen G.sourcePiece
  refine ⟨P,?_,?_⟩
  · rintro σ _ ⟨x,rfl⟩
    let z : T.obj.X := G.sourcePiece.val x
    have hz : z ∈ G.U := x.property
    exact ⟨⟨T.stable.act σ z,hG.2.2 σ z hz⟩,T.act_val σ z⟩
  let U : Variation G.sourceModel.M W.r := W.V.pullback P.regular
  obtain ⟨y⟩ := (inferInstance : Nonempty G.targetModel.X)
  obtain ⟨t,⟨C⟩⟩ := G.project_regular.exists_directImageCharts G.project_cover
    (G.targetModel.M.point y) (G.project_finite y)
  exact G.project_regular.finite_whole_of_induced G.project_cover.isOpenMap G.project_finite
    G.project_surjective C U (h d p hp ⟨_,C.push U,W.weight⟩)

theorem affineWholeArithmetic_iff_rational : AffineWholeArithmetic ↔ RationalWholeTest := by
  refine ⟨fun h d q hq W => h d _ _ (rationalMap_algebraic q) W,fun h _ p hp ha W => ?_⟩
  let B := obj p hp
  have hb : B.M.StableOverAlgebraics := stable p ha hp
  exact h.arithmetic B hb W _ (hb.defined_of_mapsTo isClosed_univ (fun _ _ _ => mem_univ _))
end
end ZilberPink.Coordinates
