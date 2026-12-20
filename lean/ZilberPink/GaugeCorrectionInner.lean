import ZilberPink.YRMoving
import ZilberPink.AANLoopChange

/-!
# Correcting an intertwiner by the inner derivation action

Conjugation taking every loop into the complex bracket
group acts on the whole monodromy Lie algebra. Recover
a genuine bracket automorphism by using its adjoint action.
-/

namespace ZilberPink.Coordinates.Variation.MonodromySplit

open Matrix Set EndHodge
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {hs : M.Smooth} {z : X}
    (D : V.MonodromySplit hs z) {T : Mat D.s}

private theorem maps_bracketGroup (hd : T.det ≠ 0)
    (h : ∀ e ∈ D.moving.variation.monodromyGroup z, D.E.PreservesBracket (T*e.l*T⁻¹)) :
    MapsTo (sandwich T T⁻¹) (D.moving.variation.algebraicMonodromy z) D.E.bracketGroup := by
  apply D.E.rational_bracketGroup.mapsTo_frameClosure
  · intro i j
    exact FrameRegular.sum Finset.univ fun k => (FrameRegular.sum Finset.univ fun l =>
      (FrameRegular.const (T i l)).mul (FrameRegular.entry l k)).mul (FrameRegular.const (T⁻¹ k j))
  · rintro _ ⟨e,_,rfl⟩
    exact e.det_left_ne_zero
  · exact fun _ ht => (det_conjugate hd).trans_ne ht.1
  rintro _ ⟨e,he,rfl⟩
  exact ⟨(det_conjugate hd).trans_ne e.det_left_ne_zero,h e he⟩

theorem exists_adjoint_intertwiner (hd : T.det ≠ 0)
    (h : ∀ e ∈ D.moving.variation.monodromyGroup z, D.E.PreservesBracket (T*e.l*T⁻¹)) :
    ∃ C : Mat D.s, C.det ≠ 0 ∧ D.E.PreservesBracket C ∧
      ∀ x, D.E.adjointMap ℂ (C.mulVec x) = T * D.E.adjointMap ℂ x * T⁻¹ := by
  have hu := isUnit_iff_ne_zero.mpr hd
  have hk : sandwich T T⁻¹ 1 = 1 := by
    change T * 1 * T⁻¹ = 1
    rw [mul_one,mul_nonsing_inv _ hu]
  let J := D.E.adjointMap ℂ
  let B := (sandwich T T⁻¹).comp J
  have hi (x) : B x ∈ J.range := by
    have hx := sandwich_lie_of_mapsTo (D.maps_bracketGroup hd h) hk (D.adjointMap_mem_monodromyLie x)
    have hm : pack (B x) ∈ D.moving.variation.monodromySpace z :=
      (pack_mem_lieSubspace (D.moving.variation.rational_algebraicMonodromy z)).mpr (D.lie_bracketGroup_le hx)
    rw [← D.bracketMatrix_range, ← D.E.structureMatrix_complex] at hm
    obtain ⟨v,hv⟩ := hm
    exact ⟨v,(congrArg unpack hv).trans (unpack_pack _)⟩
  let L := LinearEquiv.ofInjective J (D.adjointMap_injective ℂ)
  let F := L.symm.toLinearMap.comp (B.codRestrict J.range hi)
  let C := LinearMap.toMatrix' F
  have he (x) : D.E.adjointMap ℂ (C.mulVec x) = T * D.E.adjointMap ℂ x * T⁻¹ := by
    rw [show C.mulVec x = F x from LinearMap.toMatrix'_mulVec _ _]
    exact congrArg Subtype.val (L.apply_symm_apply ⟨B x,hi x⟩)
  have hc : Function.Injective C.mulVec := by
    intro x y hh
    have hh' := congrArg (fun v => T⁻¹ * D.E.adjointMap ℂ v * T) hh
    apply D.adjointMap_injective ℂ
    simpa only [he,mul_assoc,nonsing_inv_mul _ hu,mul_one,nonsing_inv_mul_cancel_left _ _ hu] using hh'
  refine ⟨C,((isUnit_iff_isUnit_det _).mp (mulVec_injective_iff_isUnit.mp hc)).ne_zero,?_,he⟩
  intro x y
  apply D.adjointMap_injective ℂ
  rw [he,D.E.adjoint_br ℂ D.moving_br_matrix,D.E.adjoint_br ℂ D.moving_br_matrix,he,he]
  simp only [mul_sub,sub_mul,mul_assoc,nonsing_inv_mul_cancel_left _ _ hu]

end
end ZilberPink.Coordinates.Variation.MonodromySplit
