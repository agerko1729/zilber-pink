import ZilberPink.MUBased

/-!
# Uniqueness of transported Hodge filtrations

For two weight-zero variations with full monodromy Lie
algebra, an invertible identification of their loop
operators preserves the entire Hodge decomposition
at every point in the reference marking.
-/

namespace ZilberPink.Coordinates

open Set Matrix

variable {r : ℕ} {A : Mat r}

namespace WeightZeroMap

variable {a b : Fin r → ℤ} {B C : Mat r} (h : WeightZeroMap A a B b C) (ha : A.det ≠ 0)

include h ha

theorem inverse : WeightZeroMap A⁻¹ b C a B := by
  intro t ht
  have hu := isUnit_iff_ne_zero.mpr ha
  simpa only [mul_assoc, A.nonsing_inv_mul_cancel_left _ hu, A.mul_nonsing_inv hu, mul_one] using
    congrArg (fun T => A⁻¹ * T * A⁻¹) (h t ht).symm

theorem piece_image (hb : B.det ≠ 0) (hc : C.det ≠ 0) (p : ℤ) :
    A.mulVec '' piece a B p = piece b C p := by
  refine Subset.antisymm (image_subset_iff.mpr (h.maps_piece hb hc p)) fun v hv => ?_
  exact ⟨_, (h.inverse ha).maps_piece hc hb p hv,
    by rw [mulVec_mulVec, A.mul_nonsing_inv (isUnit_iff_ne_zero.mpr ha), one_mulVec]⟩

theorem step_image (hb : B.det ≠ 0) (hc : C.det ≠ 0) (p : ℤ) :
    A.mulVec '' step a B p = step b C p := by
  refine Subset.antisymm (image_subset_iff.mpr (h.maps_step hb hc p)) fun v hv => ?_
  exact ⟨_, (h.inverse ha).maps_step hc hb p hv,
    by rw [mulVec_mulVec, A.mul_nonsing_inv (isUnit_iff_ne_zero.mpr ha), one_mulVec]⟩

end WeightZeroMap

namespace Variation

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {V W : Variation M r} {hs : M.Smooth} {z x : X}

omit [IrreducibleSpace X] in
theorem loopMap_conjugation_of_intertwines (ha : A.det ≠ 0)
    (h : ∀ γ : Path (M.point z) (M.point z), A * (V.transportChange γ).l = (W.transportChange γ).l * A) :
    V.LoopMap W z (sandwich A A⁻¹) := by
  intro γ
  change A * (V.transportChange γ).l * A⁻¹ = _
  rw [h, mul_assoc, A.mul_nonsing_inv (isUnit_iff_ne_zero.mpr ha), mul_one]

theorem moving_hodge_uniqueness (hv : V.weight = 0) (hw : W.weight = 0)
    (hV : V.FullMonodromyLie hs z) (hW : W.FullMonodromyLie hs z) (ha : A.det ≠ 0)
    (h : ∀ γ : Path (M.point z) (M.point z), A * (V.transportChange γ).l = (W.transportChange γ).l * A)
    (δ : Path (M.point x) (M.point z)) (p : ℤ) :
    A.mulVec '' piece V.label (V.transportedFrame δ).val p = piece W.label (W.transportedFrame δ).val p ∧
    A.mulVec '' step V.label (V.transportedFrame δ).val p = step W.label (W.transportedFrame δ).val p := by
  have he := (loopMap_conjugation_of_intertwines ha h).transported_weightZeroMap ha hV hW hv hw δ
  exact ⟨he.piece_image ha (V.transportedFrame δ).property (W.transportedFrame δ).property p,
    he.step_image ha (V.transportedFrame δ).property (W.transportedFrame δ).property p⟩

end Variation
end ZilberPink.Coordinates
