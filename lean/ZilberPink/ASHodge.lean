import ZilberPink.ASSeed

/-!
# The identity has Hodge type (0,0)

At the point on the diagonal both factors have the
same reference marking and the same Hodge torus.
-/

namespace ZilberPink.Coordinates.Variation.SquareSpan

open Set HodgeSum EndHodge

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {z : X} {hs : M.Smooth} (D : V.SquareSpan z hs)

theorem torus_encode {T : Mat r} (ht : T ∈ V.loopSpan z) {t : ℂ} (ha : t ≠ 0)
    (A : Mat r) (hA : A = torusOperator V.weight V.label (V.H z z) t)
    (hbt : A * T * A⁻¹ ∈ V.loopSpan z) :
    (torusOperator 0 D.sub.label (D.sub.H ⟨z, z⟩ ⟨z, z⟩) t).mulVec (D.encode T) =
      D.encode (A * T * A⁻¹) := by
  let y : M.Product M := ⟨z, z⟩
  let W := V.squarePair.based (M.smooth_segre M hs hs) y
  have hB := (V.polarized z z (V.covers z)).basis
  have ht' : A.det ≠ 0 := hA ▸ torus_invertible _ _ _ hB (torusOperator_mem _ _ _ hB ha)
  have he : torusOperator W.weight W.label (W.H y y) t = block A A := by
    rw [based_H, referenceTransport_self, RationalChange.one_l, one_mul]
    change torusOperator V.weight (Fin.append V.label V.label) (block (V.H z z) (V.H z z)) t = _
    rw [torus_block _ _ _ hB hB, hA]
  have hh : D.E.A * torusOperator 0 D.sub.label (D.sub.H y y) t = action (block A A) * D.E.A := by
    rw [← he, action_torusOperator _ _ (W.polarized y y (W.covers y)).basis ha]
    exact D.sub.compatible y y (W.covers y) t ha
  apply D.E.injective
  rw [Matrix.mulVec_mulVec, hh, ← Matrix.mulVec_mulVec, D.decode_encode ht, D.decode_encode hbt]
  apply (unpackEquiv (r + r)).injective
  change unpack ((action (block A A)).mulVec (pack (homBlock T))) = unpack (pack (homBlock (A * T * A⁻¹)))
  rw [action, unpack_mulVec, unpack_pack, unpack_pack, block_inv ht' ht', block_mul_homBlock, homBlock_mul_block]

theorem seed_hodge {t : ℂ} (ht : t ≠ 0) :
    (torusOperator 0 D.sub.label (D.sub.H ⟨z, z⟩ ⟨z, z⟩) t).mulVec D.seed = D.seed := by
  let A := torusOperator V.weight V.label (V.H z z) t
  have hb := (V.polarized z z (V.covers z)).basis
  have ha : A.det ≠ 0 := torus_invertible _ _ _ hb (torusOperator_mem _ _ _ hb ht)
  have he : A * 1 * A⁻¹ = 1 := by rw [mul_one, A.mul_nonsing_inv (isUnit_iff_ne_zero.mpr ha)]
  have hh : A * 1 * A⁻¹ ∈ V.loopSpan z := he.symm ▸ V.loopSpan_one z
  rw [seed, D.torus_encode (V.loopSpan_one z) ht A rfl hh, he]

end ZilberPink.Coordinates.Variation.SquareSpan
