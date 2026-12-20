import ZilberPink.ComparisonTraceLift
import ZilberPink.PointRealizationQuotient
import ZilberPink.MIProjection

/-!
# Comparison of moving loop actions without a common weight

A linear comparison of loop matrices induces a surjection
between the monodromy Lie spaces and an intertwiner of
their adjoint actions.
-/

namespace ZilberPink.Coordinates.Variation.LoopMap

open Set
open scoped Matrix.Norms.Elementwise

variable {X : Type} [TopologicalSpace X] {n r s : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {W : Variation M s} {z : X} {F : Mat r →ₗ[ℂ] Mat s}
    (h : V.LoopMap W z F)

include h

theorem map_lie :
    (lieSpace (V.rational_algebraicMonodromy z)).map F = lieSpace (W.rational_algebraicMonodromy z) := by
  have he : (fderiv ℂ F 1).toLinearMap = F := by
    change (fderiv ℂ (LinearMap.toContinuousLinearMap F) 1).toLinearMap = _
    rw [ContinuousLinearMap.fderiv]
    rfl
  rw [← he]
  apply h.regularHom.map_lieSpace_of_dominant _ _ h.maps_algebraicMonodromy
  intro T hT
  apply MatrixWords.affine_mono _ hT.2
  rintro _ ⟨_,⟨γ,rfl⟩,rfl⟩
  exact ⟨_,mem_matrixClosure _ ⟨γ,rfl⟩,h γ⟩

private theorem act_loop (γ : Path (M.point z) (M.point z)) {T : Mat r} (ht : T ∈ V.loopSpan z) :
    F ((V.transportChange γ).l * T * (V.transportChange γ).l⁻¹) =
      (W.transportChange γ).l * F T * (W.transportChange γ).l⁻¹ := by
  induction ht using Submodule.span_induction with
  | mem A ha =>
    obtain ⟨_,⟨δ,rfl⟩,rfl⟩ := ha
    rw [h δ,Matrix.inv_eq_right_inv (V.transportChange γ).lv,Matrix.inv_eq_right_inv (W.transportChange γ).lv]
    simpa only [transportChange_trans_mul,RationalChange.mul_l,transportChange_symm_l]
      using h (γ.symm.trans (δ.trans γ))
  | zero => simp
  | add _ _ _ _ ha hb => simp only [mul_add,add_mul,map_add,ha,hb]
  | smul _ _ _ ha => simp only [Matrix.mul_smul,Matrix.smul_mul,map_smul,ha]

theorem exists_moving_loopMap [IrreducibleSpace X] {hs : M.Smooth} (E : V.MonodromySplit hs z)
    (D : W.MonodromySplit hs z) :
    ∃ K : Mat E.s →ₗ[ℂ] Mat D.s, E.moving.variation.LoopMap D.moving.variation z K := by
  let J := lieSpace (V.rational_algebraicMonodromy z)
  obtain ⟨P,hP⟩ := E.E.exists_adjoint_quotient D.E (J:=J) E.monodromy F
    (fun σ _ hv => (h.rational σ (V.lie_le_loopSpan z hv)).2)
    (by change D.E.space = EndHodge.subspace ((lieSpace (V.rational_algebraicMonodromy z)).map F)
        rw [h.map_lie]; exact D.monodromy)
  refine ⟨P.l,fun γ => ?_⟩
  let A := (V.transportChange γ).l
  let B := (W.transportChange γ).l
  have ha : A ∈ V.algebraicMonodromy z := mem_matrixClosure _ ⟨γ,rfl⟩
  have hv := V.rational_algebraicMonodromy z
  have hn : A ∈ normalizer J := hv.groupNormalizer_le
    ⟨hv.det_ne ha,fun T ht => hv.mul_mem _ (hv.mul_mem A ha T ht) _ (hv.inv_mem ha)⟩
  have hp := hP A B (fun T ht => ⟨hn.2 T ht,h.act_loop γ (V.lie_le_loopSpan z ht)⟩)
  have hA : E.E.Ad A = (E.moving.variation.transportChange γ).l := by
    unfold A
    rw [← V.based_loop hs z γ]
    exact E.moving.Ad_transport γ
  have hB : D.E.Ad B = (D.moving.variation.transportChange γ).l := by
    unfold B
    rw [← W.based_loop hs z γ]
    exact D.moving.Ad_transport γ
  change P.q * _ * P.sectionMap = _
  rw [← hA,← hB,hp,Matrix.mul_assoc,P.right_inv,Matrix.mul_one]

end ZilberPink.Coordinates.Variation.LoopMap
