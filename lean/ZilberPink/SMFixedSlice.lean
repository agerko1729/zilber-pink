import ZilberPink.SMSliceEquations
import ZilberPink.IntegralFlags

/-!
# Discreteness of a fixed filtration in a varying ambient frame

Project the frame to an endomorphism subsystem. Its filtration
has only one possible value locally if all values are related
to the central one by integral isometries.
-/

namespace ZilberPink.Coordinates.EndHodge

open Filter Set
open scoped Matrix.Norms.Elementwise Topology

variable {r s : ℕ} {a : Fin r → ℤ} {b : Fin s → ℤ}
    {B : Mat r} {C : Mat s} {P : MTQuotient (r*r) s} {Q : Matrix (Fin s) (Fin s) ℚ}

private theorem steps_equal {A D : Mat s} (hA : A.det ≠ 0) (hD : D.det ≠ 0)
    (h : ∀ p, step b A p ⊆ step b D p) (p : ℤ) : step b A p = step b D p := by
  have he : flagMatch b D A = 0 := by
    funext ⟨i,j⟩
    change (if b i < b j then (D.adjugate * A) i j else 0) = 0
    by_cases hl : b i < b j
    · rw [if_pos hl]
      have hz := (mem_step_iff b D (isUnit_iff_ne_zero.mpr hD) _ _).mp
        (h _ (column_mem_step b A j)) i hl.not_ge
      change (D⁻¹ * A) i j = 0 at hz
      rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul] at hz
      exact (mul_eq_zero.mp hz).resolve_left (inv_ne_zero hD)
    · exact if_neg hl
  exact ((flagMatch_eq_zero b hD hA).mp he p).symm

theorem eventually_projected_parabolic (hB : B.det ≠ 0) (hC : Polarized 0 b Q C)
    (ha : WeightZeroMap P.sectionMap b C (label a) (action B)) :
    ∀ᶠ T in 𝓝 (1 : Mat r), T.det ≠ 0 → ∀ (H : Mat r) (D : Mat s), H.det ≠ 0 →
      (∀ p, step a (T * B) p = step a H p) → Polarized 0 b Q D →
      P.Compatible 0 (label a) (action H) b D →
      (integralFlagTransports b Q Q C D).Nonempty → P.l (action T) ∈ parabolicSpace b C := by
  let F := fun T : Mat r => P.l (action T) * C
  have h₀ : F 1 = C := by simp only [F, action_one, P.l_one, one_mul]
  have hF : ContinuousAt F 1 :=
    (((LinearMap.toContinuousLinearMap P.l).continuous.continuousAt.comp
      (analytic_action_at (B := 1) (by simp)).continuousAt).mul continuousAt_const)
  have ht : Tendsto (fun T : Mat r => (C, F T)) (𝓝 1) (𝓝 (C, C)) := by
    simpa only [h₀] using (continuousAt_const.prodMk hF : ContinuousAt (fun T => (C, F T)) 1).tendsto
  have hd : ∀ᶠ T in 𝓝 (1 : Mat r), (F T).det ≠ 0 :=
    ((continuous_id.matrix_det.continuousAt).comp hF).eventually_ne (by simpa only [Function.comp_apply, id_eq, h₀] using hC.basis)
  have hm := eventually_integralFlagTransports_subset hC.mem_polarizedFrames hC.mem_polarizedFrames
  filter_upwards [hd, ht.eventually hm] with T hd hm hT H D hH he hD hp htr
  have hTB : (T * B).det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero hT hB
  have he' (p) : step b (F T) p = step b D p := by
    apply steps_equal hd hD.basis _ p
    intro q
    rw [show step b (F T) q = (P.l (action T)).mulVec '' step b C q from columnSpace_mul _ _ _]
    rintro _ ⟨v,hv,rfl⟩
    rw [P.l_apply, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    apply WeightZeroMap.maps_step hp (action_det_ne hH) hD.basis q
    rw [← step_eq hTB hH he, action_mul, show step _ _ q = _ from columnSpace_mul _ _ _]
    exact ⟨_, ha.maps_step hC.basis (action_det_ne hB) q hv, rfl⟩
  obtain ⟨e, hi, hq, he⟩ := htr
  have he₀ : e ∈ integralFlagTransports b Q Q C C :=
    hm hC.mem_polarizedFrames ⟨hd,D,hD,he'⟩ ⟨hi,hq,fun p => (he p).trans (he' p).symm⟩
  intro p v hv
  have h : step b (F T) p = step b C p := (he' p).trans ((he p).symm.trans (he₀.2.2 p))
  rw [← h, show step b (F T) p = _ from columnSpace_mul _ _ _]
  exact ⟨v,hv,rfl⟩

end ZilberPink.Coordinates.EndHodge
