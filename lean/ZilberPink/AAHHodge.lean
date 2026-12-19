import ZilberPink.AAHLattice

/-!
# Hodge realization of the regular representation of the loop order

The marked vector represents the identity. The marked covector
reads the trace in the original representation. Both are
of type $(0,0)$ at the reference point.
-/

namespace ZilberPink.Coordinates.Variation.SquareSpan

open Set Module

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {z : X} {hs : M.Smooth} (D : V.SquareSpan z hs)
    (B : Basis (Fin D.s) ℤ (V.loopOrder z))

theorem orderChange_seed {i : Fin D.s} (hi : B i = 1) :
    (D.orderChange B).l.mulVec D.seed = Pi.single i 1 := by
  have he : (D.orderChange B).v.mulVec (Pi.single i 1) = D.seed := by
    rw [Matrix.mulVec_single_one]
    change D.orderVector (B i) = _
    rw [hi,D.orderVector_one]
  rw [← he,Matrix.mulVec_mulVec,(D.orderChange B).lv,Matrix.one_mulVec]

theorem orderVariation_torus (t : ℂ) :
    torusOperator 0 (D.orderVariation B).label ((D.orderVariation B).H z z) t =
      (D.orderChange B).act (torusOperator 0 D.pointed.label (D.pointed.H z z) t) := by
  change torusOperator 0 D.pointed.label (((D.orderLattice B).variation hs).H z z) t = _
  rw [ReferenceLattice.H_self]
  change torusOperator 0 D.pointed.label ((D.orderChange B).l * D.pointed.H z z) t = _
  simp only [torusOperator,Matrix.mul_inv_rev,Matrix.inv_eq_right_inv (D.orderChange B).lv,
    RationalChange.act,mul_assoc]

theorem orderVariation_seed_hodge {i : Fin D.s} (hi : B i = 1) {t : ℂ} (ht : t ≠ 0) :
    (torusOperator 0 (D.orderVariation B).label ((D.orderVariation B).H z z) t).mulVec (Pi.single i 1) =
      Pi.single i 1 := by
  have he : (torusOperator 0 D.pointed.label (D.pointed.H z z) t).mulVec D.seed = D.seed := D.seed_hodge ht
  rw [← D.orderChange_seed B hi,D.orderVariation_torus,RationalChange.act,Matrix.mulVec_mulVec,
    mul_assoc,(D.orderChange B).vl,mul_one,← Matrix.mulVec_mulVec,he]

theorem orderVariation_row_hodge {t : ℂ} (ht : t ≠ 0) (v : Vec D.s) :
    ∑ i, ((D.orderPointed B).row i : ℂ) *
      (torusOperator 0 (D.orderVariation B).label ((D.orderVariation B).H z z) t).mulVec v i =
    ∑ i, ((D.orderPointed B).row i : ℂ) * v i := by
  rw [← D.read_orderColumns B,← D.read_orderColumns B,D.orderVariation_torus]
  let e := D.orderChange B
  let T := torusOperator 0 D.pointed.label (D.pointed.H z z) t
  change D.readTrace (e.v.mulVec ((e.l * T * e.v).mulVec v)) = D.readTrace (e.v.mulVec v)
  rw [Matrix.mulVec_mulVec,← mul_assoc,← mul_assoc,e.vl,one_mul,← Matrix.mulVec_mulVec]
  exact D.read_hodge ht _

theorem orderPointed_coefficient {i : Fin D.s} (hi : B i = 1) (a : FundamentalGroup M.Points (M.point z)) :
    Trace.coefficient (D.orderPointed B) i a = (V.integerPiMatrices z a).trace :=
  Trace.regular_coefficient _ B _ hi a

theorem exists_order_realization (hr : 0 < r) :
    ∃ (B : Basis (Fin D.s) ℤ (V.loopOrder z)) (i : Fin D.s), i.val = 0 ∧ B i = 1 ∧
      let L := D.orderLattice B
      let W := L.variation hs
      let P := D.orderPointed B
      W.weight = 0 ∧ W.integerPiMatrices z = P.P ∧
        L.e.v.mulVec '' range (fun u : Fin D.s → ℤ => fun j => (u j : ℂ)) = range D.orderVector ∧
        L.e.l.mulVec D.seed = Pi.single i 1 ∧
        (∀ v, D.readTrace (L.e.v.mulVec v) = ∑ j, (P.row j : ℂ) * v j) ∧
        (∀ a, Trace.coefficient P i a = (V.integerPiMatrices z a).trace) ∧
        ∀ t : ℂ, t ≠ 0 →
          let T := torusOperator 0 W.label (W.H z z) t
          T.mulVec (Pi.single i 1) = Pi.single i 1 ∧
            ∀ v : Vec D.s, ∑ j, (P.row j : ℂ) * T.mulVec v j = ∑ j, (P.row j : ℂ) * v j := by
  obtain ⟨B,i,h₀,hi⟩ := D.exists_orderBasis_first hr
  exact ⟨B,i,h₀,hi,rfl,D.orderVariation_action B,D.orderLattice_exact B,D.orderChange_seed B hi,
    D.read_orderColumns B,D.orderPointed_coefficient B hi,
    fun _ ht => ⟨D.orderVariation_seed_hodge B hi ht,D.orderVariation_row_hodge B ht⟩⟩

end ZilberPink.Coordinates.Variation.SquareSpan
