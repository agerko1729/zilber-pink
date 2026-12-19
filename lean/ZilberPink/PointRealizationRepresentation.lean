import ZilberPink.PointRealizationPair
import ZilberPink.TSVariation
import ZilberPink.PeriodSliceInduction

/-!
# Individual Hodge representations suffice

The representing map, tensor expression and rational subquotient
can all vary from point to point. If every point is matched,
the comparison persists on every smooth slice.
-/

namespace ZilberPink.Coordinates

open Set
open scoped Matrix.Norms.Elementwise
noncomputable section

variable {A B : ModelObj} {w : ℤ} {r s : ℕ}

theorem Variation.ChartRepresentation.pointOrbitRank_le {V : Variation A.M r} {W : Variation A.M s}
    {i j x : A.X} {φ : Mat r → Mat s} (h : V.ChartRepresentation W i j φ x) :
    W.pointOrbitRank x ≤ V.pointOrbitRank x := by
  have hk := h.projection.increment h.1
  have hn := Filtered.rank_nonneg (parabolicSpace V.label (V.H i x))
    (V.chartLieSpace h.1 ⊓ (fderiv ℂ φ 1).toLinearMap.ker)
  omega

namespace WeightedVariation

variable (V : WeightedVariation A.M w) (W : WeightedVariation B.M w) {x : A.X} {y : B.X}

theorem orbitMatch_of_representation {φ : Mat W.r → Mat V.r}
    (h : RegularHom (W.V.markedGroup y y) φ)
    (he : ∀ z ≠ 0, φ (torusOperator W.V.weight W.V.label (W.V.H y y) z) =
      torusOperator V.V.weight V.V.label (V.V.H x x) z) : V.OrbitMatch W x y := by
  let C := A.product B
  let b : C.X := ⟨x,y⟩
  let P : WeightedVariation C.M w := pullback (A.M.regular_fst B.M) V
  let Q : WeightedVariation C.M w := pullback (A.M.regular_snd B.M) W
  let R := P.plus Q
  have hh : Q.V.ChartRepresentation R.V b b (fun T => HodgeSum.block (φ T) T) b := by
    have hf : RegularHom (W.V.markedGroup y y) id :=
      (TensorExpr.standard (r := W.r)).regularHom (W.V.markedGroup_rational (W.V.covers y))
    refine ⟨Q.V.covers b,R.V.covers b,h.sumMatrix hf,fun z hz => ?_⟩
    change HodgeSum.block (φ (torusOperator W.V.weight W.V.label (W.V.H y y) z))
      (torusOperator W.V.weight W.V.label (W.V.H y y) z) =
      torusOperator V.V.weight (Fin.append V.V.label W.V.label) (HodgeSum.block (V.V.H x x) (W.V.H y y)) z
    rw [he z hz,HodgeSum.torus_block _ _ _ (V.V.polarized _ _ (V.V.covers x)).basis
      (W.V.polarized _ _ (W.V.covers y)).basis,W.weight.trans V.weight.symm]
  have hq : R.V.LocalHodgeRepresentation Q.V :=
    (P.V.directSum_quotient_right Q.V (P.weight.trans Q.weight.symm)).representation
  obtain ⟨_,_,_,hg⟩ := hq b
  exact le_antisymm (hh.pointOrbitRank_le (A := C)) (hg.self.pointOrbitRank_le (A := C))

theorem orbitMatch_of_tensor {t : ℕ} (T : TensorExpr W.r t) (P : RationalSubquotient t V.r)
    (he : ∀ z ≠ 0, P.Intertwines (T.action (torusOperator W.V.weight W.V.label (W.V.H y y) z))
      (torusOperator V.V.weight V.V.label (V.V.H x x) z)) : V.OrbitMatch W x y := by
  let C := A.product B
  let b : C.X := ⟨x,y⟩
  let U : WeightedVariation C.M w := pullback (A.M.regular_fst B.M) V
  let Q : WeightedVariation C.M w := pullback (A.M.regular_snd B.M) W
  have hh : Q.V.ChartTensorSubquotient U.V b b T P b := ⟨Q.V.covers b,U.V.covers b,he⟩
  exact V.orbitMatch_of_representation W hh.representation.2.2.1 hh.representation.2.2.2

theorem finiteOptima_of_countable_matches {I : Type*} [Countable I]
    (D : I → ModelObj) (U : ∀ i, WeightedVariation (D i).M w)
    (h : ∀ i, (U i).V.FiniteOptima) (hm : ∀ x, ∃ i y, V.OrbitMatch (U i) x y) :
    V.V.FiniteOptima := by
  apply V.V.finiteOptima_iff_nondense_slices.mpr
  intro C f hf _ _ he
  letI := C.M.locallyCompactSpace_points
  letI : Nonempty C.M.Points := Nonempty.map C.M.point inferInstance
  let P := pullback hf V
  have ht : (⋃ i, P.matchedPoints (U i)) = univ := by
    apply eq_univ_of_forall
    intro a
    obtain ⟨i,y,hy⟩ := hm (f a)
    exact mem_iUnion.mpr ⟨i,y,hy⟩
  have hh : P.V.OpenOrbitBound := P.openOrbitBound_of_countable_matches D U h (by
    rw [ht,preimage_univ]
    exact not_isMeagre_of_isOpen isOpen_univ univ_nonempty)
  exact hh.nondense he

theorem finiteOptima_of_matches (h : W.V.FiniteOptima) (hm : ∀ x, ∃ y, V.OrbitMatch W x y) :
    V.V.FiniteOptima :=
  V.finiteOptima_of_countable_matches (fun _ : Unit => B) (fun _ => W) (fun _ => h) (fun x => ⟨(),hm x⟩)

end WeightedVariation
end
end ZilberPink.Coordinates
