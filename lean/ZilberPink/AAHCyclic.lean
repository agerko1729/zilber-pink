import ZilberPink.AAHDyadic

/-!
# Integer orbit of the marked column and rational orbit of the row

The vector generates the full integral fiber. The trace
covector generates the dual over any characteristic-zero
field. Its integral translates need not span the integral dual.
-/

namespace ZilberPink.Coordinates.Variation.SquareSpan

open Trace Set Module Matrix

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {z : X} {hs : M.Smooth} (D : V.SquareSpan z hs)
    (B : Basis (Fin D.s) ℤ (V.loopOrder z)) {i : Fin D.s} (hi : B i = 1)

include hi

theorem orderPointed_cyclic :
    Submodule.span ℤ (range fun a => ((D.orderPointed B).P a).mulVec (Pi.single i 1)) = ⊤ := by
  let ρ := orderRep (V.integerPiMatrices z)
  let E := B.equivFun.toLinearMap
  have he (a : FundamentalGroup M.Points (M.point z)) :
      ((D.orderPointed B).P a).mulVec (Pi.single i 1) = E (ρ a) := by
    rw [Matrix.mulVec_single_one]
    ext j
    change Algebra.leftMulMatrix B (ρ a) j i = B.repr (ρ a) j
    rw [Algebra.leftMulMatrix_eq_repr_mul,hi,mul_one]
  simp only [he]
  change Submodule.span ℤ (range (E ∘ ρ)) = ⊤
  rw [range_comp,← Submodule.map_span,show Submodule.span ℤ (range ρ) = ⊤ from orderRep_spans _,Submodule.map_top]
  exact LinearMap.range_eq_top.mpr B.equivFun.surjective

theorem orderPointed_dual (K : Type*) [Field K] [CharZero K] :
    let P := reduce (Int.castRingHom K) (D.orderPointed B)
    Submodule.span K (range fun a => P.row ᵥ* P.P a) = ⊤ := by
  classical
  let ρ := V.integerPiMatrices z
  obtain ⟨T,b,hb,_⟩ := basis_words (orderRep ρ) B i hi (orderRep_spans ρ)
  let f := Int.castRingHom K
  let P := reduce f (D.orderPointed B)
  let U := Submodule.span K (range fun a => P.row ᵥ* P.P a)
  let A := Trace.gram P Subtype.val (fun j a => f (b j a))
  have hd : A.det ≠ 0 := by
    unfold A P
    rw [reduce_gram,← RingHom.map_det]
    exact Int.cast_ne_zero.mpr (regular_det_ne_zero (orderRep ρ) B (orderTrace ρ) hb (V.loopOrder_nondegenerate z hs))
  have ht : A.transpose.mulVecLin.range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro v
    refine ⟨A.transpose⁻¹.mulVec v,?_⟩
    change A.transpose.mulVec (A.transpose⁻¹.mulVec v) = v
    have h : IsUnit A.transpose.det := isUnit_iff_ne_zero.mpr (by rwa [Matrix.det_transpose])
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ h,Matrix.one_mulVec]
  change U = ⊤
  apply top_unique
  rw [← ht,Matrix.range_mulVecLin]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨j,rfl⟩
  change (∑ a : T, f (b j a) • (P.row ᵥ* P.P a.val)) ∈ U
  exact U.sum_mem fun a _ => U.smul_mem _ (Submodule.subset_span (mem_range_self a.val))

end ZilberPink.Coordinates.Variation.SquareSpan
