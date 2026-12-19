import ZilberPink.EmbeddedRationalLift

/-!
# Rational embedded tests recover all arithmetic bases
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open AffinePrincipal AffinePrincipal.Markers

theorem EmbeddedRationalTest.arithmetic (h : EmbeddedRationalTest) (A : ModelObj)
    (hA : A.M.StableOverAlgebraics) (W : WeightedVariation A.M 0) : W.V.ArithmeticOptimaFinite := by
  apply W.V.arithmeticOptimaFinite_of_pieces hA
  intro Y hY
  rw [← (hA.envelope_eq_iff Y).mpr hY]
  let T := envelopeModel hA Y
  obtain ⟨d,F,hF⟩ := T.stable.exists_coverProjection
  obtain ⟨p,hp,hd⟩ := rational_multiple F.p F.ne_zero hF.1
  have ha : PrimeChart.ArithmeticProjection.Algebraic (cut (rationalMap d p)) :=
    (map_cut p) ▸ rationalMap_algebraic (rationalCut p)
  let G := F.refineTo (cut_ne _ (rationalMap_ne hp)) (hd.trans (dvd_cut _))
  have hG : G.Arithmetic T.stable := F.arithmetic_refineTo _ _ hF ha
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
    G.project_surjective C U (h.onCut p hp (C.push U))

theorem embeddedRationalTest_iff_rational : EmbeddedRationalTest ↔ RationalWholeTest := by
  refine ⟨fun h d q hq W => ?_,RationalWholeTest.embedded⟩
  let B := obj _ (rationalMap_ne hq)
  have hb : B.M.StableOverAlgebraics := stable _ (rationalMap_algebraic q) _
  exact h.arithmetic B hb W _ (hb.defined_of_mapsTo isClosed_univ (fun _ _ _ => mem_univ _))

theorem analyticZilberPink_iff_embeddedRational (h : ComplexAffineRealizations) :
    AnalyticZilberPink ↔ EmbeddedRationalTest :=
  (analyticZilberPink_iff_rational h).trans embeddedRationalTest_iff_rational.symm
end
end ZilberPink.Coordinates
