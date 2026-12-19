import ZilberPink.YRFrozenLie
import ZilberPink.YRFrozenTorus

/-!
# Compatibility of the recovered inclusion

Both the actual loops and every torus transported to
the base point act compatibly on the recovered Lie
algebra in the endomorphisms of the restricted square.
-/

namespace ZilberPink.Coordinates.Variation.MonodromySplit

open Set Arithmetic EndHodge

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {hs : M.Smooth} {z : X}
    (D : V.MonodromySplit hs z) (B : D.moving.variation.SquareSpan z hs)

private theorem frozenMatrix_intertwines {A P : Mat D.s} {C : Mat B.s}
    (ha : A.det ≠ 0) (hc : C.det ≠ 0) (had : D.E.bracketMatrix * A = action A * D.E.bracketMatrix)
    (h : ∀ T ∈ D.moving.variation.loopSpan z, P * T * A⁻¹ ∈ D.moving.variation.loopSpan z ∧
      C.mulVec (B.encode T) = B.encode (P * T * A⁻¹)) :
    D.frozenMatrix B * A = action C * D.frozenMatrix B := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  have he : D.E.adjointMap ℂ (A.mulVec v) = A * D.E.adjointMap ℂ v * A⁻¹ := by
    change unpack ((D.E.structureMatrix.map (Int.castRingHom ℂ)).mulVec (A.mulVec v)) =
      A * unpack ((D.E.structureMatrix.map (Int.castRingHom ℂ)).mulVec v) * A⁻¹
    rw [D.E.structureMatrix_complex, Matrix.mulVec_mulVec, had, ← Matrix.mulVec_mulVec, action, unpack_mulVec]
  have hu : B.rightAction (D.E.adjointMap ℂ (A.mulVec v)) * C = C * B.rightAction (D.E.adjointMap ℂ v) := by
    refine Matrix.ext_iff_mulVec.mpr fun w => ?_
    obtain ⟨T,ht,rfl⟩ := B.encode_surj w
    have hm := D.moving.variation.loopSpan_mul z ht (D.adjointMap_mem_loopSpan v)
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, (h _ ht).2, B.rightAction_encode _ (h _ ht).1,
      B.rightAction_encode _ ht, (h _ hm).2, he]
    simp only [mul_assoc, A.nonsing_inv_mul_cancel_left _ (isUnit_iff_ne_zero.mpr ha)]
  have hh : D.frozenAction B (A.mulVec v) = C * D.frozenAction B v * C⁻¹ := by
    rw [D.frozenAction_apply, D.frozenAction_apply, mul_neg, neg_mul, ← hu, mul_assoc,
      C.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hc), mul_one]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, D.frozenMatrix_mulVec, D.frozenMatrix_mulVec]
  apply (unpackEquiv B.s).injective
  change unpack (pack (D.frozenAction B (A.mulVec v))) = unpack ((action C).mulVec (pack (D.frozenAction B v)))
  rw [action, unpack_mulVec, unpack_pack, unpack_pack, hh]

theorem frozenMatrix_loop (γ : Path (M.point z) (M.point z)) :
    D.frozenMatrix B * (D.moving.variation.transportChange γ).l =
      (B.frozen.endomorphisms.transportChange γ).l * D.frozenMatrix B := by
  let V' := D.moving.variation
  let A := V'.transportChange γ
  rw [end_transport]
  apply D.frozenMatrix_intertwines B (P := 1) A.det_left_ne_zero (B.frozen.transportChange γ).det_left_ne_zero
    (D.bracketMatrix_transport γ)
  intro T hT
  have he := B.rightAction_loop γ.symm
  rw [Path.symm_symm] at he
  have hi : A.l⁻¹ = (V'.transportChange γ.symm).l := by
    rw [transportChange_symm_l, Matrix.inv_eq_right_inv A.lv]
  rw [one_mul, hi, ← he]
  exact ⟨V'.loopSpan_mul z hT (V'.loop_mem_span z γ.symm), B.rightAction_encode _ hT⟩

theorem frozenMatrix_action_torus {x : X} (γ : Path (M.point x) (M.point z)) {t : ℂ} (ht : t ≠ 0) :
    D.frozenMatrix B * torusOperator 0 D.moving.label (D.moving.variation.transportedFrame γ).val t =
      action (torusOperator 0 B.frozen.label (B.frozen.transportedFrame γ).val t) * D.frozenMatrix B := by
  let A := torusOperator 0 D.moving.label (D.moving.variation.transportedFrame γ).val t
  let P := torusOperator 0 D.moving.label (D.moving.H z z) t
  let C := torusOperator 0 B.frozen.label (B.frozen.transportedFrame γ).val t
  have ha := (D.moving.variation.transportedFrame γ).property
  have hb := (B.frozen.transportedFrame γ).property
  have hd : A.det ≠ 0 := torus_invertible 0 D.moving.label _ ha (torusOperator_mem _ _ _ ha ht)
  have he : C.det ≠ 0 := torus_invertible 0 B.frozen.label _ hb (torusOperator_mem _ _ _ hb ht)
  refine D.frozenMatrix_intertwines B (P := P) hd he (D.bracketMatrix_transported_torus γ ht) ?_
  intro T hT
  exact B.frozen_transported_encode γ D.fullLie hT ht

theorem frozenMatrix_transported_torus {x : X} (γ : Path (M.point x) (M.point z)) {t : ℂ} (ht : t ≠ 0) :
    D.frozenMatrix B * torusOperator 0 D.moving.label (D.moving.variation.transportedFrame γ).val t =
      torusOperator 0 B.frozen.endomorphisms.label (B.frozen.endomorphisms.transportedFrame γ).val t *
        D.frozenMatrix B := by
  rw [D.frozenMatrix_action_torus B γ ht,
    action_torusOperator 0 B.frozen.label (B.frozen.transportedFrame γ).property ht]
  have he : (B.frozen.endomorphisms.transportedFrame γ).val = action (B.frozen.transportedFrame γ).val := by
    change (B.frozen.endomorphisms.transportChange γ).l * action (B.frozen.H x x) =
      action ((B.frozen.transportChange γ).l * B.frozen.H x x)
    rw [end_transport, action_mul]
  rw [he]
  rfl

end ZilberPink.Coordinates.Variation.MonodromySplit
