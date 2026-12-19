import ZilberPink.ASRecover
import ZilberPink.ASTransport
import ZilberPink.MUBracket

/-!
# Hodge compatibility along the diagonal

A single inclusion in the base marking works on every
transported flag along every path to that marking.
-/

namespace ZilberPink.Coordinates.Variation

open Set HodgeSum EndHodge

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {x z : X} {hs : M.Smooth}

theorem SquareSpan.transported_encode (D : V.SquareSpan z hs) (γ : Path (M.point x) (M.point z))
    {T : Mat r} (ht : T ∈ V.loopSpan z) {t : ℂ} (ha : t ≠ 0)
    (A : Mat r) (hA : A = torusOperator V.weight V.label (V.transportedFrame γ).val t)
    (hbt : A * T * A⁻¹ ∈ V.loopSpan z) :
    (torusOperator 0 D.diagonal.label (D.diagonal.transportedFrame γ).val t).mulVec (D.encode T) =
      D.encode (A * T * A⁻¹) := by
  let δ := M.regular_diagonal.onPath γ
  let W := V.squarePair.based (M.smooth_segre M hs hs) ⟨z, z⟩
  have hB := (V.transportedFrame γ).property
  have ht' : A.det ≠ 0 := hA ▸ torus_invertible _ _ _ hB (torusOperator_mem _ _ _ hB ha)
  have hb : (W.transportedFrame δ).val = block (V.transportedFrame γ).val (V.transportedFrame γ).val := by
    rw [based_transportedFrame]
    change (V.squarePair.transportChange δ).l * block (V.H x x) (V.H x x) = _
    rw [V.squarePair_diagonal, block_mul]
    rfl
  have he : torusOperator W.weight W.label (W.transportedFrame δ).val t = block A A := by
    rw [hb]
    change torusOperator V.weight (Fin.append V.label V.label) _ t = _
    rw [torus_block _ _ _ hB hB, hA]
  have hh := Subsystem.end_transported_torus W δ D.sub ha
  rw [he] at hh
  have hd : (D.diagonal.transportedFrame γ).val = (D.sub.variation.transportedFrame δ).val :=
    congrArg Subtype.val (D.sub.variation.pullback_transportedFrame M.regular_diagonal γ)
  rw [hd]
  change (torusOperator 0 D.sub.label _ t).mulVec (D.encode T) = _
  apply D.E.injective
  rw [Matrix.mulVec_mulVec, hh, ← Matrix.mulVec_mulVec, D.decode_encode ht, D.decode_encode hbt]
  apply (unpackEquiv (r + r)).injective
  change unpack ((action (block A A)).mulVec (pack (homBlock T))) = unpack (pack (homBlock (A * T * A⁻¹)))
  rw [action, unpack_mulVec, unpack_pack, unpack_pack, block_inv ht' ht', block_mul_homBlock, homBlock_mul_block]

namespace MonodromySplit

variable (D : V.MonodromySplit hs z) (B : D.moving.variation.SquareSpan z hs)

theorem diagonalMatrix_transported_torus (γ : Path (M.point x) (M.point z)) {t : ℂ} (ht : t ≠ 0) :
    torusOperator 0 B.diagonal.label (B.diagonal.transportedFrame γ).val t * D.diagonalMatrix B =
      D.diagonalMatrix B * torusOperator 0 D.moving.label (D.moving.variation.transportedFrame γ).val t := by
  let A := torusOperator 0 D.moving.label (D.moving.variation.transportedFrame γ).val t
  have ha := D.bracketMatrix_transported_torus γ ht
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  have he : unpack (D.E.bracketMatrix.mulVec (A.mulVec v)) =
      A * unpack (D.E.bracketMatrix.mulVec v) * A⁻¹ := by
    rw [Matrix.mulVec_mulVec, ha, ← Matrix.mulVec_mulVec, action, unpack_mulVec]
  have hh := D.bracket_mem_loopSpan (A.mulVec v)
  rw [he] at hh
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, D.diagonalMatrix_mulVec, D.diagonalMatrix_mulVec, he]
  exact B.transported_encode γ (D.bracket_mem_loopSpan v) ht A rfl hh

end MonodromySplit
end ZilberPink.Coordinates.Variation
