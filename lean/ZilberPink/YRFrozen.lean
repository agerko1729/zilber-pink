import ZilberPink.AVSTransport
import ZilberPink.ASCommute
import ZilberPink.ATMonodromy

/-!
# The square restricted to the first slot

The second argument is frozen at the reference point.
A reverse loop acts by right multiplication by the
original loop matrix. Evaluation on the cyclic seed
recovers that matrix.
-/

namespace ZilberPink.Coordinates.Variation

open Set Arithmetic HodgeSum

variable {X : Type} [TopologicalSpace X] {n r s : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {W : Variation M s} {z : X}

theorem maps_monodromyLie_of_reverse {F : Mat r →ₗ[ℂ] Mat s}
    (h : ∀ γ : Path (M.point z) (M.point z), F (V.transportChange γ).l = (W.transportChange γ.symm).l) :
    MapsTo F (lie (V.algebraicMonodromy z)) (lie (W.algebraicMonodromy z)) := by
  have he : F 1 = 1 := by
    have a := h (.refl _)
    rw [show (Path.refl (M.point z)).symm = .refl _ by apply Path.ext; rfl,
      V.transportChange_refl_l, W.transportChange_refl_l] at a
    exact a
  intro T hT
  apply (tangent_iff_lie_matrixClosure (W.monodromyGroup z) (F T)).mp
  have ht := (tangent_iff_lie_matrixClosure (V.monodromyGroup z) T).mpr hT
  intro d v p hp
  have hv : Vanishes (RationalChange.l '' (V.monodromyGroup z : Set (RationalChange r)))
      (fun i => (v i).comp F) p := by
    rintro _ ⟨_,⟨γ,rfl⟩,rfl⟩
    simp only [LinearMap.comp_apply, h γ]
    exact hp _ ⟨_,⟨γ.symm,rfl⟩,rfl⟩
  simpa only [LinearMap.comp_apply, he] using ht d _ p hv

namespace SquareSpan

variable [IrreducibleSpace X] {hs : M.Smooth} (B : V.SquareSpan z hs)

noncomputable def frozen : Variation M B.s := B.sub.variation.pullback (M.regular_mk_right M z)

noncomputable def rightAction : Mat r →ₗ[ℂ] Mat B.s where
  toFun T := B.sandwichMatrix ℂ T 1
  map_add' _ _ := by
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    simp only [Matrix.add_mulVec, sandwichMatrix_mulVec, mul_add, map_add]
  map_smul' _ _ := by
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    simp only [Matrix.smul_mulVec, sandwichMatrix_mulVec, mul_smul_comm, map_smul, RingHom.id_apply]

theorem rightAction_encode (T : Mat r) {A : Mat r} (ha : A ∈ V.loopSpan z) :
    (B.rightAction T).mulVec (B.encode A) = B.encode (A * T) := by
  change (B.sandwichMatrix ℂ T 1).mulVec (B.encodeField ℂ A) = _
  rw [B.sandwichMatrix_mulVec, one_mul, B.decodeField_complex ha]
  rfl

noncomputable def evalSeed : Mat B.s →ₗ[ℂ] Mat r where
  toFun T := B.decodeField ℂ (T.mulVec B.seed)
  map_add' _ _ := by rw [Matrix.add_mulVec, map_add]
  map_smul' _ _ := by rw [Matrix.smul_mulVec, map_smul]; rfl

theorem evalSeed_rightAction {A : Mat r} (ha : A ∈ V.loopSpan z) : B.evalSeed (B.rightAction A) = A := by
  change B.decodeField ℂ ((B.rightAction A).mulVec (B.encode 1)) = A
  rw [B.rightAction_encode _ (V.loopSpan_one z), one_mul]
  exact B.decodeField_complex ha

theorem rightAction_mul (A : Mat r) {T : Mat r} (ht : T ∈ V.loopSpan z) :
    B.rightAction (T * A) = B.rightAction A * B.rightAction T := by
  refine Matrix.ext_iff_mulVec.mpr fun x => ?_
  obtain ⟨C,hc,rfl⟩ := B.encode_surj x
  rw [← Matrix.mulVec_mulVec, B.rightAction_encode _ hc, B.rightAction_encode _ hc,
    B.rightAction_encode _ (V.loopSpan_mul z hc ht), mul_assoc]

theorem rightAction_loop (γ : Path (M.point z) (M.point z)) :
    B.rightAction (V.transportChange γ).l = (B.frozen.transportChange γ.symm).l := by
  refine Matrix.ext_iff_mulVec.mpr fun x => ?_
  obtain ⟨C,hc,rfl⟩ := B.encode_surj x
  rw [B.rightAction_encode _ hc, frozen, pullback_transportChange, B.transport_left γ hc]

theorem evalSeed_loop (γ : Path (M.point z) (M.point z)) :
    B.evalSeed (B.frozen.transportChange γ).l = (V.transportChange γ.symm).l := by
  have h := B.rightAction_loop γ.symm
  rw [Path.symm_symm] at h
  rw [← h, B.evalSeed_rightAction (V.loop_mem_span z γ.symm)]

theorem rightAction_evalSeed {A : Mat B.s} (ha : A ∈ B.frozen.loopSpan z) :
    B.rightAction (B.evalSeed A) = A := by
  induction ha using Submodule.span_induction with
  | mem _ h => obtain ⟨_,⟨γ,rfl⟩,rfl⟩ := h; rw [B.evalSeed_loop,B.rightAction_loop,Path.symm_symm]
  | zero => simp
  | add _ _ _ _ hx hy => rw [map_add,map_add,hx,hy]
  | smul _ _ _ hx => rw [map_smul,map_smul,hx]

theorem frozen_lie_eq :
    (lieSpace (V.rational_algebraicMonodromy z)).map B.rightAction =
      lieSpace (B.frozen.rational_algebraicMonodromy z) := by
  refine le_antisymm ?_ fun T ht => ?_
  · rintro _ ⟨A,ha,rfl⟩
    exact maps_monodromyLie_of_reverse B.rightAction_loop ha
  exact ⟨B.evalSeed T, maps_monodromyLie_of_reverse B.evalSeed_loop ht,
    B.rightAction_evalSeed (B.frozen.lie_le_loopSpan z ht)⟩

end SquareSpan
end ZilberPink.Coordinates.Variation
