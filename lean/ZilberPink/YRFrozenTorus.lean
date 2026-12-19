import ZilberPink.YRFrozen
import ZilberPink.ASCarry

/-!
# Transported tori on the restricted square

The action on a loop-span matrix is by the reference
torus on the left and the inverse transported torus
on the right.
-/

namespace ZilberPink.Coordinates.Variation.SquareSpan

open Set Arithmetic EndHodge HodgeSum

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {z : X} {hs : M.Smooth}
    (B : V.SquareSpan z hs)
    {x : X} (γ : Path (M.point x) (M.point z))

theorem frozen_transported_encode (h : V.FullMonodromyLie hs z) {T : Mat r} (hT : T ∈ V.loopSpan z)
    {t : ℂ} (ht : t ≠ 0) :
    let A := torusOperator V.weight V.label (V.transportedFrame γ).val t
    let P := torusOperator V.weight V.label (V.H z z) t
    P * T * A⁻¹ ∈ V.loopSpan z ∧
    (torusOperator 0 B.frozen.label (B.frozen.transportedFrame γ).val t).mulVec (B.encode T) =
      B.encode (P * T * A⁻¹) := by
  let A := torusOperator V.weight V.label (V.transportedFrame γ).val t
  let P := torusOperator V.weight V.label (V.H z z) t
  have ha := (V.transportedFrame γ).property
  have hp := (V.polarized z z (V.covers z)).basis
  have hm : A ∈ V.algebraicMonodromy z :=
    h.generic_le (V.torus_transportedFrame γ (torusOperator_mem _ _ _ ha ht))
  have hn : P ∈ V.algebraicMonodromy z :=
    h.generic_le (V.torus_subset_genericGroup z (torusOperator_mem _ _ _ hp ht))
  have hk : P * T * A⁻¹ ∈ V.loopSpan z := V.loopSpan_mul z
    (V.loopSpan_mul z (V.algebraicMonodromy_le_loopSpan z hn) hT)
    (V.algebraicMonodromy_le_loopSpan z ((V.rational_algebraicMonodromy z).inv_mem hm))
  refine ⟨hk,?_⟩
  let δ := (M.regular_mk_right M z).onPath γ
  let W := V.squarePair.based (M.smooth_segre M hs hs) ⟨z, z⟩
  have h₁ : (M.regular_fst M).onPath δ = γ := by apply Path.ext; rfl
  have h₂ : (M.regular_snd M).onPath δ = Path.refl (M.point z) := by apply Path.ext; rfl
  have hb : (W.transportedFrame δ).val = block (V.transportedFrame γ).val (V.H z z) := by
    rw [based_transportedFrame]
    change (V.squarePair.transportChange δ).l * block (V.H x x) (V.H z z) = _
    rw [V.squarePair_transport, h₁, h₂, V.transportChange_refl_l, block_mul, one_mul]
    rfl
  have he : torusOperator W.weight W.label (W.transportedFrame δ).val t = block A P := by
    rw [hb]
    change torusOperator V.weight (Fin.append V.label V.label) _ t = _
    exact torus_block _ _ _ ha hp t
  have hh := Subsystem.end_transported_torus W δ B.sub ht
  rw [he] at hh
  have hd : (B.frozen.transportedFrame γ).val = (B.sub.variation.transportedFrame δ).val :=
    congrArg Subtype.val (B.sub.variation.pullback_transportedFrame (M.regular_mk_right M z) γ)
  rw [hd]
  change (torusOperator 0 B.sub.label _ t).mulVec (B.encode T) = B.encode (P * T * A⁻¹)
  apply B.E.injective
  rw [Matrix.mulVec_mulVec, hh, ← Matrix.mulVec_mulVec, B.decode_encode hT, B.decode_encode hk]
  apply (unpackEquiv (r + r)).injective
  change unpack ((action (block A P)).mulVec (pack (homBlock T))) = unpack (pack (homBlock (P * T * A⁻¹)))
  rw [action, unpack_mulVec, unpack_pack, unpack_pack, block_inv hm.1 hn.1, block_mul_homBlock, homBlock_mul_block]

end ZilberPink.Coordinates.Variation.SquareSpan
