import ZilberPink.MUTorus
import ZilberPink.MRBased

/-!
# Uniqueness in the reference marking

Compare the splittings transported along the same path.
The change of basis at the reference point can be any
invertible complex matrix intertwining all based loops.
-/

namespace ZilberPink.Coordinates.Variation

open HodgeSum Set

variable {X : Type} [TopologicalSpace X] {n r s : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (W : Variation M s) (hw : V.weight = W.weight) {x z : X}
    (γ : Path (M.point x) (M.point z))

theorem torus_transportedFrame : hodgeTorus V.weight V.label (V.transportedFrame γ).val ⊆ V.genericGroup z := by
  simpa only [returningFrame_one, Path.symm_symm] using V.torus_returningFrame γ.symm 1

theorem directSum_transportedFrame :
    ((V.directSum W hw).transportedFrame γ).val = block (V.transportedFrame γ).val (W.transportedFrame γ).val := by
  change ((V.directSum W hw).transportChange γ).l * block (V.H x x) (W.H x x) = _
  rw [V.directSum_transport, block_mul]
  rfl

theorem joint_transported_torus {t : ℂ} (ht : t ≠ 0) :
    block (torusOperator V.weight V.label (V.transportedFrame γ).val t)
      (torusOperator W.weight W.label (W.transportedFrame γ).val t) ∈ (V.directSum W hw).genericGroup z := by
  let U := V.directSum W hw
  have hu := U.torus_transportedFrame γ (torusOperator_mem _ _ _ (U.transportedFrame γ).property ht)
  change torusOperator V.weight (Fin.append V.label W.label) ((V.directSum W hw).transportedFrame γ).val t ∈
    (V.directSum W hw).genericGroup z at hu
  rw [V.directSum_transportedFrame, torus_block _ _ _ (V.transportedFrame γ).property (W.transportedFrame γ).property] at hu
  simpa only [hw] using hu

variable [IrreducibleSpace X] {V} {U : Variation M r} {A : Mat r} {hs : M.Smooth}
    (h : V.LoopMap U z (sandwich A A⁻¹)) (he : V.weight = U.weight) (hA : A.det ≠ 0)
    (hV : V.FullMonodromyLie hs z) (hU : U.FullMonodromyLie hs z)

include h he hA hV hU

theorem LoopMap.transported_torus_unique (δ : Path (M.point x) (M.point z)) {t : ℂ} (ht : t ≠ 0) :
    A * torusOperator V.weight V.label (V.transportedFrame δ).val t =
      torusOperator U.weight U.label (U.transportedFrame δ).val t * A :=
  h.torus_unique he hA hV hU (V.transportedFrame δ).property (U.transportedFrame δ).property
    (V.torus_transportedFrame δ) (U.torus_transportedFrame δ) (fun _ ht => V.joint_transported_torus U he δ ht) ht

omit he in
theorem LoopMap.transported_weightZeroMap (hv : V.weight = 0) (hu : U.weight = 0)
    (δ : Path (M.point x) (M.point z)) :
    WeightZeroMap A V.label (V.transportedFrame δ).val U.label (U.transportedFrame δ).val := by
  intro t ht
  simpa only [hv, hu] using h.transported_torus_unique (hv.trans hu.symm) hA hV hU δ ht

end ZilberPink.Coordinates.Variation
