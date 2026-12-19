import ZilberPink.HodgeProductEmbedding
import ZilberPink.HodgeProductVariation
import ZilberPink.MTDirectProjection
import ZilberPink.MKAdjoint

/-!
# A weight change retaining the original orbit drops

For a weight-zero variation V and a nonzero auxiliary variation W
of any weight, adjoin W to their tensor product. The inclusion
of V into the endomorphisms of this direct sum intertwines all
the Hodge tori and changes of marking.
-/

namespace ZilberPink.Coordinates.Variation

noncomputable section
open HodgeProduct HodgeSum

variable {X : Type} [TopologicalSpace X] {n r s : ℕ} {M : ProjectiveModel X n}
  (V : Variation M r) (W : Variation M s) (hw : V.weight = 0)

def pairedTensor : Variation M (r*s+s) :=
  (V.tensorProduct W).directSum W (by rw [tensorProduct_weight,hw,zero_add])

@[simp] theorem pairedTensor_weight : (V.pairedTensor W hw).weight = W.weight := by
  change V.weight + W.weight = W.weight
  rw [hw,zero_add]

variable {i j x : X}

theorem pairedTensor_torus (hi : x ∈ (V.pairedTensor W hw).patch i) {z : ℂ} (hz : z ≠ 0) :
    torusOperator (V.pairedTensor W hw).weight (V.pairedTensor W hw).label ((V.pairedTensor W hw).H i x) z =
      block (box (torusOperator V.weight V.label (V.H i x) z) (torusOperator W.weight W.label (W.H i x) z))
        (torusOperator W.weight W.label (W.H i x) z) := by
  have hV := (V.polarized i x hi.1.1).basis
  have hW := (W.polarized i x hi.2).basis
  change torusOperator (V.weight+W.weight) (Fin.append (HodgeProduct.label V.label W.label) W.label)
    (block (box (V.H i x) (W.H i x)) (W.H i x)) z = _
  rw [torus_block _ _ _ (box_det_ne hV hW) hW,torus_box _ _ _ _ hV hW hz,hw,zero_add]

theorem pairedTensor_transition (hi : x ∈ (V.pairedTensor W hw).patch i)
    (hj : x ∈ (V.pairedTensor W hw).patch j) :
    ((V.pairedTensor W hw).transition hi hj).l =
      block (box (V.transition hi.1.1 hj.1.1).l (W.transition hi.2 hj.2).l) (W.transition hi.2 hj.2).l := by
  change (block (box (V.change i j x) (W.change i j x)) (W.change i j x)).map (Int.castRingHom ℂ) = _
  rw [block_map,box_map]
  rfl

theorem inclusion_change (hi : x ∈ (V.pairedTensor W hw).patch i)
    (hj : x ∈ (V.pairedTensor W hw).patch j) :
    inclusion r s * (V.transition hi.1.1 hj.1.1).l =
      ((V.pairedTensor W hw).endomorphisms.transition hi hj).l * inclusion r s := by
  let U := V.pairedTensor W hw
  have he : (U.endomorphisms.transition hi hj).l = EndHodge.action (U.transition hi hj).l :=
    U.endomorphism_change hi hj
  rw [he,V.pairedTensor_transition W hw hi hj]
  exact inclusion_mul (V.transition hi.1.1 hj.1.1).det_left_ne_zero (W.transition hi.2 hj.2).det_left_ne_zero

theorem inclusion_torus (hi : x ∈ (V.pairedTensor W hw).patch i) :
    (V.pairedTensor W hw).endomorphisms.ChartInclusion V i i (inclusion r s) x := by
  refine ⟨hi,hi.1.1,fun z hz => ?_⟩
  rw [endomorphisms_torusOperator _ hi hz,pairedTensor_torus _ _ _ hi hz]
  exact inclusion_mul
    (torus_invertible V.weight V.label (V.H i x) (V.polarized i x hi.1.1).basis
      (torusOperator_mem _ _ _ (V.polarized i x hi.1.1).basis hz))
    (torus_invertible W.weight W.label (W.H i x) (W.polarized i x hi.2).basis
      (torusOperator_mem _ _ _ (W.polarized i x hi.2).basis hz))

theorem pairedTensor_subobject (hs : 0 < s) :
    (V.pairedTensor W hw).endomorphisms.LocalHodgeSubobject V := by
  let U := V.pairedTensor W hw
  refine ⟨hw.symm,fun x => ⟨x,x,inclusion r s,inclusion_map r s,inclusion_injective r hs,
    (U.openPatch x x (U.covers x)).mono ?_⟩⟩
  exact fun _ hy => V.inclusion_torus W hw hy

theorem pairedTensor_representation (hs : 0 < s) :
    (V.pairedTensor W hw).LocalHodgeRepresentation V :=
  (V.pairedTensor W hw).representation_endomorphisms.trans (V.pairedTensor_subobject W hw hs).quotient.representation

end
end ZilberPink.Coordinates.Variation
