import ZilberPink.FlagSlice

/-!
# Differential of the normalized filtration frame

Directions preserving the flag are killed at every nearby point.
At the center the differential retains precisely the entries
which lower the Hodge index, in the central basis.
-/

namespace ZilberPink.Coordinates.LowerGauge

open Filter
open scoped Matrix.Norms.Elementwise Topology

variable {r : ℕ} (a : Fin r → ℤ) {C : Mat r} (hC : C.det ≠ 0)

noncomputable def flagFrame (C A : Mat r) : Mat r := C * sliceCoordinates a C A

include hC in
theorem flagFrame_self : flagFrame a C C = C := by
  rw [flagFrame, sliceCoordinates_self a hC, mul_one]

include hC in
theorem analytic_flagFrame : AnalyticAt ℂ (flagFrame a C) C :=
  ((LinearMap.toContinuousLinearMap (LinearMap.mulLeft ℂ C)).analyticAt _).comp
    (analytic_sliceCoordinates a hC)

include hC in
theorem eventually_flagFrame :
    ∀ᶠ A in 𝓝 C, (flagFrame a C A).det ≠ 0 ∧ ∀ p, step a (flagFrame a C A) p = step a A p := by
  filter_upwards [eventually_sliceCoordinates a hC] with A hA
  exact ⟨by rw [flagFrame, Matrix.det_mul]; exact mul_ne_zero hC hA.1, hA.2.2⟩

private theorem line_deriv (A D : Mat r) : HasDerivAt (fun z : ℂ => A + z • D) D 0 := by
  simpa only [one_smul, id_eq] using ((hasDerivAt_id (0 : ℂ)).smul_const D).const_add A

private theorem line_step {A D : Mat r} (hA : A.det ≠ 0) (hD : ∀ i j, a i < a j → (A⁻¹ * D) i j = 0)
    (z : ℂ) (hz : (A + z • D).det ≠ 0) : ∀ p, step a A p = step a (A + z • D) p := by
  apply (flagMatch_eq_zero a hA hz).mp
  funext ⟨i, j⟩
  change (if a i < a j then (A.adjugate * (A + z • D)) i j else 0) = 0
  by_cases hij : a i < a j
  · rw [if_pos hij]
    have hh : (A⁻¹ * (A + z • D)) i j = 0 := by
      have hn : i ≠ j := fun e => hij.ne (congrArg a e)
      rw [mul_add, mul_smul_comm, A.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hA),
        Matrix.add_apply, Matrix.smul_apply, hD _ _ hij]
      simp [hn]
    rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul] at hh
    exact (mul_eq_zero.mp hh).resolve_left (inv_ne_zero hA)
  · exact if_neg hij

include hC in
theorem eventually_deriv_flagFrame_upper : ∀ᶠ A in 𝓝 C, ∀ D : Mat r,
    (∀ i j, a i < a j → (A⁻¹ * D) i j = 0) → fderiv ℂ (flagFrame a C) A D = 0 := by
  filter_upwards [(eventually_sliceCoordinates a hC).eventually_nhds,
    (analytic_flagFrame a hC).eventually_analyticAt,
    continuous_id.matrix_det.continuousAt.eventually_ne hC] with A hs hf hA D hD
  let g := fun z : ℂ => A + z • D
  have h₀ : g 0 = A := by simp [g]
  have hd : HasDerivAt g D 0 := line_deriv A D
  have ht : Tendsto g (𝓝 0) (𝓝 A) := h₀ ▸ hd.continuousAt.tendsto
  have he : flagFrame a C ∘ g =ᶠ[𝓝 0] fun _ => flagFrame a C A := by
    filter_upwards [ht.eventually hs, ht.eventually (continuous_id.matrix_det.continuousAt.eventually_ne hA)]
      with z hz hu
    have hh := hs.self_of_nhds
    have h := eq_of_lower_step_eq hC hz.1 hh.1 hz.2.1 hh.2.1 fun p =>
      (hz.2.2 p).trans ((line_step a hA hD z hu p).symm.trans (hh.2.2 p).symm)
    exact congrArg (C * ·) h
  exact (hf.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd h₀.symm).unique
    ((hasDerivAt_const 0 _).congr_of_eventuallyEq he)

include hC in
theorem deriv_flagFrame_lower {L : Mat r} (hL : ∀ i j, a j ≤ a i → L i j = 0) :
    fderiv ℂ (flagFrame a C) C (C * L) = C * L := by
  let g := fun z : ℂ => C + z • (C * L)
  have h₀ : g 0 = C := by simp [g]
  have hd : HasDerivAt g (C * L) 0 := line_deriv C (C * L)
  have ht : Tendsto g (𝓝 0) (𝓝 C) := h₀ ▸ hd.continuousAt.tendsto
  have he : flagFrame a C ∘ g =ᶠ[𝓝 0] g := by
    filter_upwards [ht.eventually (eventually_sliceCoordinates a hC),
      ht.eventually (continuous_id.matrix_det.continuousAt.eventually_ne hC)] with z hz hu
    let T := 1 + z • L
    have heq : C * T = g z := by simp [T, g, mul_add]
    have hn : T.det ≠ 0 := by
      have hh : (C * T).det ≠ 0 := heq.symm ▸ hu
      rw [Matrix.det_mul] at hh
      exact right_ne_zero_of_mul hh
    have hl (i j) (h : a j ≤ a i) : T i j = (1 : Mat r) i j := by simp [T, hL _ _ h]
    have hh := eq_of_lower_step_eq hC hz.1 hn hz.2.1 hl (fun p => by rw [heq, hz.2.2 p])
    exact (congrArg (C * ·) hh).trans heq
  exact ((analytic_flagFrame a hC).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd h₀.symm).unique
    (hd.congr_of_eventuallyEq he)

def loweringPart (D : Mat r) : Mat r := fun i j => if a i < a j then D i j else 0

include hC in
theorem deriv_flagFrame (D : Mat r) :
    fderiv ℂ (flagFrame a C) C D = C * loweringPart a (C⁻¹ * D) := by
  let L := loweringPart a (C⁻¹ * D)
  have hl : ∀ i j, a j ≤ a i → L i j = 0 := fun i j h => if_neg h.not_gt
  have hu : ∀ i j, a i < a j → (C⁻¹ * (D - C * L)) i j = 0 := by
    intro i j h
    rw [mul_sub, ← mul_assoc, C.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hC), one_mul,
      Matrix.sub_apply, show L i j = (C⁻¹ * D) i j from if_pos h, sub_self]
  have hh := (eventually_deriv_flagFrame_upper a hC).self_of_nhds (D - C * L) hu
  rw [map_sub, deriv_flagFrame_lower a hC hl] at hh
  exact sub_eq_zero.mp hh

end ZilberPink.Coordinates.LowerGauge
