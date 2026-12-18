import ZilberPink.DetectorDomain
import ZilberPink.FlagSlice
import ZilberPink.LocalLieExp
import ZilberPink.VariationGauge

/-!
# Local detector equations for a real group orbit

Use lowering coordinates for a fixed polarized splitting. The
central filtration frame may be any basis displaying its flag.
For solutions of the filtered detector equations the lowering
matrix gives a holomorphic lift into the complex group through
the identity. Small complex group elements act on this flag via
the real identity component.
-/

namespace ZilberPink.Coordinates

open Filter Tensor
open scoped Topology

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
  {G : Set (Mat r)} {A B C R : Mat r}

open scoped Matrix.Norms.Frobenius in
theorem RationalGroup.eventually_mul_real_orbit (hG : RationalGroup G)
    (hB : Polarized w a Q B) (hT : hodgeTorus w a B ⊆ G) :
    ∀ᶠ T in 𝓝 (1 : Mat r), T ∈ G → T * B ∈ orbitFrames a (realIdentityGroup G) B := by
  obtain ⟨L, ha, h₀, he⟩ := hG.exists_local_exp
  have ht : Tendsto L (𝓝 1) (𝓝 0) := h₀ ▸ ha.continuousAt.tendsto
  filter_upwards [he, ht.eventually (hG.eventually_exp_real_orbit hB hT)] with T he hm h
  rwa [he h] at hm

namespace Tensor.LineDetector

variable (D : LineDetector G) (hG : RationalGroup G)
  (hB : Polarized w a Q B) (hT : hodgeTorus w a B ⊆ G)

include hG hB hT

theorem mem_of_filtered_slice (hR : R.det ≠ 0) (hr : ∀ i j, a j ≤ a i → R i j = (1 : Mat r) i j)
    (hA : A ∈ D.filteredFrames w a) (he : ∀ p, step a (B * R) p = step a A p) :
    B * R * B⁻¹ ∈ G := by
  have hu := isUnit_iff_ne_zero.mpr hB.basis
  have hv := isUnit_iff_ne_zero.mpr hR
  have hd : (B * R).det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero hB.basis hR
  have hi : (B * R⁻¹ * B⁻¹).det ≠ 0 := by
    rw [Matrix.det_mul, Matrix.det_mul]
    exact mul_ne_zero (mul_ne_zero hB.basis (R.isUnit_nonsing_inv_det hv).ne_zero)
      (B.isUnit_nonsing_inv_det hu).ne_zero
  have hx := vanishing_below_of_step_le hA.1 hd (fun p => (he p).ge) hA.2
  rw [Matrix.mul_inv_rev, rho_mul, ← Matrix.mulVec_mulVec] at hx
  have hm := hG.inv_mem (D.lower_gauge_mem hB.basis hi (LowerGauge.inv_lower hR hr)
    (D.balanced_of_torus hB hT) hx)
  rwa [Matrix.mul_inv_rev, Matrix.mul_inv_rev, B.nonsing_inv_nonsing_inv hu,
    R.nonsing_inv_nonsing_inv hv, ← mul_assoc] at hm

open scoped Matrix.Norms.Elementwise in
/-- The ambient holomorphic map takes solutions of the detector
equations into the group. No polarization of the input frame is assumed. -/
theorem exists_filtered_lift (hC : C.det ≠ 0) (he : ∀ p, step a C p = step a B p) :
    ∃ L : Mat r → Mat r, AnalyticAt ℂ L C ∧ L C = 1 ∧
      ∀ᶠ A in 𝓝 C, A ∈ D.filteredFrames w a →
        L A ∈ G ∧ ∀ p, step a (L A * B) p = step a A p := by
  let J := LinearMap.toContinuousLinearMap (LinearMap.mulRight ℂ (C⁻¹ * B))
  have hc : J C = B := C.mul_nonsing_inv_cancel_left B (isUnit_iff_ne_zero.mpr hC)
  have hj (A : Mat r) (p : ℤ) : step a (J A) p = step a A p := by
    change step a (A * (C⁻¹ * B)) p = _
    rw [← mul_assoc, step_mul_congr (A * C⁻¹) (he p).symm,
      Matrix.nonsing_inv_mul_cancel_right _ _ (isUnit_iff_ne_zero.mpr hC)]
  let R := LowerGauge.sliceCoordinates a B ∘ J
  let S := LinearMap.toContinuousLinearMap (sandwich B B⁻¹)
  let L := S ∘ R
  have ha : AnalyticAt ℂ R C :=
    (LowerGauge.analytic_sliceCoordinates a hB.basis).comp_of_eq (J.analyticAt C) hc
  have h₀ : R C = 1 := by
    rw [show R C = LowerGauge.sliceCoordinates a B (J C) from rfl, hc,
      LowerGauge.sliceCoordinates_self a hB.basis]
  refine ⟨L, (S.analyticAt _).comp ha, ?_, ?_⟩
  · change B * R C * B⁻¹ = 1
    rw [h₀, mul_one, B.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hB.basis)]
  · have ht : Tendsto J (𝓝 C) (𝓝 B) := hc ▸ J.continuous.tendsto C
    filter_upwards [ht.eventually (LowerGauge.eventually_sliceCoordinates a hB.basis)] with A hr hA
    have hf (p) : step a (B * R A) p = step a A p := (hr.2.2 p).trans (hj A p)
    refine ⟨D.mem_of_filtered_slice hG hB hT hr.1 hr.2.1 hA hf, fun p => ?_⟩
    change step a (B * R A * B⁻¹ * B) p = step a A p
    rw [Matrix.nonsing_inv_mul_cancel_right _ _ (isUnit_iff_ne_zero.mpr hB.basis), hf]

open scoped Matrix.Norms.Elementwise in
theorem eventually_real_orbit_iff_filtered (hC : C.det ≠ 0) (he : ∀ p, step a C p = step a B p) :
    ∀ᶠ A in 𝓝 C, A ∈ orbitFrames a (realIdentityGroup G) B ↔ A ∈ D.filteredFrames w a := by
  obtain ⟨L, ha, h₀, hm⟩ := D.exists_filtered_lift hG hB hT hC he
  have ht : Tendsto L (𝓝 C) (𝓝 1) := h₀ ▸ ha.continuousAt.tendsto
  filter_upwards [hm, ht.eventually (hG.eventually_mul_real_orbit hB hT)] with A hm hh
  refine ⟨fun h => D.real_orbit_subset_filteredFrames hG hB hT h, fun h => ?_⟩
  obtain ⟨hg, hf⟩ := hm h
  obtain ⟨_, T, htg, he'⟩ := hh hg
  exact ⟨h.1, T, htg, fun p => (hf p).symm.trans (he' p)⟩

end Tensor.LineDetector

theorem RationalGroup.eventually_real_orbit_of_containment (hG : RationalGroup G)
    (hB : Polarized w a Q B) (hT : hodgeTorus w a B ⊆ G)
    (hC : C.det ≠ 0) (he : ∀ p, step a C p = step a B p) :
    ∀ᶠ A in 𝓝 C, (∃ H, Polarized w a Q H ∧ (∀ p, step a A p = step a H p) ∧ hodgeTorus w a H ⊆ G) →
      A ∈ orbitFrames a (realIdentityGroup G) B := by
  obtain ⟨D⟩ := exists_lineDetector hG
  filter_upwards [D.eventually_real_orbit_iff_filtered hG hB hT hC he,
    continuous_id.matrix_det.continuousAt.eventually_ne hC] with A h hd ha
  obtain ⟨H, hH, he', ht⟩ := ha
  exact h.mpr (D.mem_filteredFrames_of_torus hH ht hd he')

end ZilberPink.Coordinates
