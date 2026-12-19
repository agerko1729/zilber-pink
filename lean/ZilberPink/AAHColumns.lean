import ZilberPink.AAHBasis
import ZilberPink.Trace

/-!
# The order basis in the pointed fiber

Its columns intertwine the original pointed action and
integral left multiplication. The row uses the trace in
the original variation.
-/

namespace ZilberPink.Coordinates.Variation.SquareSpan

open Set Module

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {z : X} {hs : M.Smooth} (D : V.SquareSpan z hs)
    (B : Basis (Fin D.s) ℤ (V.loopOrder z))

noncomputable def orderColumns : Mat D.s := fun i j => D.orderVector (B j) i

theorem orderColumns_det : (D.orderColumns B).det ≠ 0 := by
  have he : (D.orderColumns B).mulVecLin.range = ⊤ := by
    rw [Matrix.range_mulVecLin]
    exact D.orderVector_span B
  obtain ⟨C,hC⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp
    (show Function.Surjective (D.orderColumns B).mulVec from LinearMap.range_eq_top.mp he)
  exact Matrix.det_ne_zero_of_right_inverse hC

theorem orderColumns_repr (x : V.loopOrder z) :
    (D.orderColumns B).mulVec (fun i => (B.repr x i : ℂ)) = D.orderVector x := by
  ext i
  have h := congrFun (D.orderVector_expansion B x) i
  change (∑ j, D.orderVector (B j) i * (B.repr x j : ℂ)) = _
  simpa only [Finset.sum_apply,Pi.smul_apply,zsmul_eq_mul,mul_comm] using h

noncomputable def orderPointed : Trace.Pointed (FundamentalGroup M.Points (M.point z)) (Fin D.s) ℤ :=
  Trace.regular (Trace.orderRep (V.integerPiMatrices z)) B (Trace.orderTrace (V.integerPiMatrices z))

theorem orderVector_action (a : FundamentalGroup M.Points (M.point z)) (u : V.loopOrder z) :
    (D.pointed.piMatrices (M.point z) a).mulVec (D.orderVector u) =
      D.orderVector (Trace.orderRep (V.integerPiMatrices z) a * u) := by
  change _ = D.encode (V.loopOrderCast z _)
  rw [map_mul,V.loopOrderCast_rep]
  obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective a.toPath
  change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = a at hγ
  subst a
  exact D.pointed_loop γ (V.loopOrderCast_mem z u)

theorem orderColumns_action (a : FundamentalGroup M.Points (M.point z)) :
    D.pointed.piMatrices (M.point z) a * D.orderColumns B =
      D.orderColumns B * ((D.orderPointed B).P a).map (Int.castRingHom ℂ) := by
  ext i j
  change (D.pointed.piMatrices (M.point z) a).mulVec (D.orderVector (B j)) i =
    (D.orderColumns B).mulVec (fun k => (Algebra.leftMulMatrix B (Trace.orderRep (V.integerPiMatrices z) a) k j : ℂ)) i
  simp only [Algebra.leftMulMatrix_eq_repr_mul,D.orderColumns_repr,D.orderVector_action]

theorem read_orderVector (u : V.loopOrder z) :
    D.readTrace (D.orderVector u) = (Trace.orderTrace (V.integerPiMatrices z) u : ℂ) := by
  change D.readTrace (D.encode (V.loopOrderCast z u)) = _
  rw [D.read_encode (V.loopOrderCast_mem z u)]
  change (∑ j, (u.val j j : ℂ)) = (↑(∑ j, u.val j j) : ℂ)
  rw [Int.cast_sum]

theorem read_orderColumns (v : Vec D.s) :
    D.readTrace ((D.orderColumns B).mulVec v) = ∑ i, ((D.orderPointed B).row i : ℂ) * v i := by
  have hv : (D.orderColumns B).mulVec v = ∑ i, v i • D.orderVector (B i) := by
    ext j
    change (∑ i, D.orderVector (B i) j * v i) = _
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]
  rw [hv,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,smul_eq_mul,D.read_orderVector,mul_comm]
  rfl

end ZilberPink.Coordinates.Variation.SquareSpan
