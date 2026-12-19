import ZilberPink.MRSpan
import ZilberPink.MRTransport
import ZilberPink.MXBlock

/-!
# Hodge equivariance of relations among loop matrices

Apply normalization in the joint system, then take the
diagonal blocks. The linear map need not be a group
homomorphism on either generic group.
-/

namespace ZilberPink.Coordinates.Variation

open Set HodgeSum

variable {X : Type} [TopologicalSpace X] {n r s : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {W : Variation M s} {z : X}
    {F : Mat r →ₗ[ℂ] Mat s} (h : V.LoopMap W z F) (hw : V.weight = W.weight)

include h in
theorem LoopMap.of_joint {T : Mat (r + s)} (hT : T ∈ (V.directSum W hw).loopSpan z) :
    firstMat T ∈ V.loopSpan z ∧ F (firstMat T) = secondMat T := by
  induction hT using Submodule.span_induction with
  | mem A hA =>
    obtain ⟨_, ⟨γ, rfl⟩, rfl⟩ := hA
    rw [V.directSum_transport, firstMat_block, secondMat_block]
    exact ⟨V.loop_mem_span z γ, h γ⟩
  | zero => exact ⟨(V.loopSpan z).zero_mem, F.map_zero⟩
  | add A B _ _ hA hB =>
    exact ⟨(V.loopSpan z).add_mem hA.1 hB.1, (F.map_add _ _).trans (congrArg₂ (· + ·) hA.2 hB.2)⟩
  | smul x A _ hA =>
    exact ⟨(V.loopSpan z).smul_mem _ hA.1, (F.map_smul x _).trans (congrArg (x • ·) hA.2)⟩

variable [IrreducibleSpace X] (hs : M.Smooth)

include h hs in
theorem LoopMap.equivariant {A : Mat r} {B : Mat s} (hab : block A B ∈ (V.directSum W hw).genericGroup z)
    {T : Mat r} (ht : T ∈ V.loopSpan z) :
    A * T * A⁻¹ ∈ V.loopSpan z ∧ F (A * T * A⁻¹) = B * F T * B⁻¹ := by
  let U := V.directSum W hw
  have hh := U.normalMonodromy_smooth hs z hab
  have hd := hh.1
  rw [block_det, mul_ne_zero_iff] at hd
  let f := sandwich A A⁻¹
  let g := sandwich B B⁻¹
  change f T ∈ V.loopSpan z ∧ F (f T) = g (F T)
  induction ht using Submodule.span_induction with
  | mem S hS =>
    obtain ⟨_, ⟨γ, rfl⟩, rfl⟩ := hS
    have hs' := hh.2 _ (mem_matrixClosure (U.monodromyGroup z) ⟨γ, rfl⟩)
    have he := h.of_joint hw (U.algebraicMonodromy_le_loopSpan z hs')
    rw [show (U.transportChange γ).l = _ from V.directSum_transport W hw γ,
      block_inv hd.1 hd.2, block_mul, block_mul, firstMat_block, secondMat_block] at he
    rw [h γ]
    exact he
  | zero => simp
  | add S T _ _ hS hT =>
    simp only [map_add, hS.2, hT.2, and_true]
    exact (V.loopSpan z).add_mem hS.1 hT.1
  | smul x S _ hS =>
    simp only [map_smul, hS.2, and_true]
    exact (V.loopSpan z).smul_mem _ hS.1

end ZilberPink.Coordinates.Variation
