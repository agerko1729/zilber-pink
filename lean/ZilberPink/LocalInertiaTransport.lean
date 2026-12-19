import ZilberPink.LocalInertiaPath
import ZilberPink.PathFlags

/-!
# Loops staying over a flag neighborhood

Return each flag to the reference marking along the initial
segment and a fixed reference path. Every such loop acts
in one conjugate of the central stabilizer.
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter PolarizedQuotient unitInterval
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {y z : X} (η : Path (M.point y) (M.point z)) {Γ : Subgroup (RationalChange r)}
    (hΓ : V.monodromyGroup z ≤ Γ)

theorem mk_transportedFrame :
    PolarizedQuotient.mk Γ ⟨(V.transportedFrame η).val,(V.polarized_transportedFrame η).mem_polarizedFrames⟩ =
      V.polarizedPeriodMap hΓ (M.point y) := by
  apply forget_injective Γ
  rw [V.forget_polarizedPeriodMap,M.value_point]
  exact (V.chosenPeriodMap_eq_class hΓ η).symm

variable (hs : M.Smooth) (hQ : ∀ e ∈ Γ, ∀ v u, pairing (V.Q z) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q z) v u)
    (hI : ∀ e ∈ Γ, e.integral) {C : polarizedFrames V.weight V.label (V.Q z)} (F : FlagWindow C)
    (γ : Path (M.point y) (M.point y))

omit [IrreducibleSpace X] in
private theorem return_at_reference (t : I) :
    (V.transportChange η).l * V.returningFrame γ t =
      (V.transportedFrame (x := M.value (γ t)) ((initialPath γ t).symm.trans η)).val := by
  rw [V.returningFrame_eq]
  let y' := M.value (γ t)
  let α := (initialPath γ t).symm
  change (V.transportChange η).l * ((V.transportChange α).l * V.H y' y') =
    (V.transportChange (α.trans η)).l * V.H y' y'
  rw [V.transportChange_trans_mul,RationalChange.mul_l,mul_assoc]

include hs hQ hI in
theorem conjugate_mem_flagStabilizer (ht : ∀ t, V.polarizedPeriodMap hΓ (γ t) ∈ F.region Γ)
    {e : RationalChange r} (he : e ∈ Γ) (hfit : F.Admits (V.transportedFrame η).val e) :
    (e * V.transportChange η) * V.transportChange γ * (e * V.transportChange η)⁻¹ ∈ flagStabilizer Γ C := by
  let m := V.transportChange η
  let H := fun t => m.l * V.returningFrame γ t
  let T := m * V.transportChange γ * m⁻¹
  have hT : T ∈ Γ := by
    apply hΓ
    refine ⟨η.symm.trans (γ.trans η),?_⟩
    rw [V.transportChange_trans_mul,V.transportChange_symm,V.transportChange_trans_mul]
  have hH (t) : Polarized V.weight V.label (V.Q z) (H t) :=
    (V.polarized_returningFrame γ t).transport_isometry m (V.transportChange_isometry η)
  have hm (t) : PolarizedQuotient.mk Γ ⟨H t,(hH t).mem_polarizedFrames⟩ ∈ F.region Γ := by
    let δ : Path (M.point (M.value (γ t))) (M.point z) := (initialPath γ t).symm.trans η
    have hh : (⟨H t,(hH t).mem_polarizedFrames⟩ : polarizedFrames _ _ _) =
        ⟨(V.transportedFrame δ).val,(V.polarized_transportedFrame δ).mem_polarizedFrames⟩ :=
      Subtype.ext (V.return_at_reference η γ t)
    rw [hh,V.mk_transportedFrame δ hΓ,M.point_value]
    exact ht t
  have hl (t : I) : ∃ A : I → Mat r, ContinuousAt A t ∧
      ∀ᶠ u in 𝓝 t, (A u).det ≠ 0 ∧ ∀ p, step V.label (A u) p = step V.label (H u) p := by
    obtain ⟨A,hA,h⟩ := V.returningFrame_local hs γ t
    refine ⟨fun u => m.l * A u,continuousAt_const.mul hA,?_⟩
    filter_upwards [h] with u hu
    refine ⟨by rw [Matrix.det_mul];exact mul_ne_zero m.det_left_ne_zero hu.1,fun p => ?_⟩
    exact (columnSpace_mul ..).trans ((congrArg (m.l.mulVec '' ·) (hu.2 p)).trans (columnSpace_mul ..).symm)
  have h₀ : H 0 = (V.transportedFrame η).val := by unfold H;rw [V.returningFrame_zero];rfl
  have h₁ : T.l * H 1 = H 0 := by
    unfold H
    rw [V.returningFrame_zero,V.returningFrame_one]
    change T.l * (m.l * ((V.transportChange γ.symm).l * V.H y y)) = _
    rw [V.transportChange_symm,← mul_assoc,← RationalChange.mul_l,← mul_assoc,← RationalChange.mul_l]
    simp only [T,inv_mul_cancel_right,mul_inv_cancel_right]
  rw [← h₀] at hfit
  have h := F.coset_of_preconnected hQ hI H hH hm hl (Γ.mul_mem he hT) he (F.admits_mul hfit h₁) hfit
  simpa only [T,m,mul_inv_rev,mul_assoc] using h

end ZilberPink.Coordinates.Variation
