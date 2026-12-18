import ZilberPink.FlagCoordinates

/-!
# A local holomorphic slice for flags

Fix an invertible central frame. A nearby flag has a unique
representative in that frame times a lowering unipotent matrix.
The representative depends holomorphically on the input frame.
-/

namespace ZilberPink.Coordinates

/-- Lowering coordinates for all flags represented in the set of frames. -/
def flagSlice {r : ℕ} (a : Fin r → ℤ) (S : Set (Mat r)) (C : Mat r) : Set (Mat r) :=
  {R | R.det ≠ 0 ∧ (∀ j k, a k ≤ a j → R j k = (1 : Mat r) j k) ∧ C * R ∈ S}

end ZilberPink.Coordinates

namespace ZilberPink.Coordinates.LowerGauge

open Filter Module
open scoped Topology Matrix.Norms.Elementwise

variable {r : ℕ} {a : Fin r → ℤ} {C S T : Mat r}

/-- Inversion preserves the lowering unipotent condition. -/
theorem inv_lower (hT : T.det ≠ 0)
    (ht : ∀ i j, a j ≤ a i → T i j = (1 : Mat r) i j) :
    ∀ i j, a j ≤ a i → T⁻¹ i j = (1 : Mat r) i j := by
  classical
  intro i k hik
  let W := T⁻¹ - 1
  have hWT : W * T = 1 - T := by
    rw [show W = T⁻¹ - 1 from rfl, sub_mul, T.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hT), one_mul]
  apply sub_eq_zero.mp
  change W i k = 0
  by_contra hk
  let L := Finset.univ.filter fun j => W i j ≠ 0
  have hk' : k ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
  obtain ⟨j, hj, hmin⟩ := L.exists_min_image a ⟨k, hk'⟩
  have hij := (hmin k hk').trans hik
  have he : (W * T) i j = (W * 1) i j := by
    simp only [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro l _
    by_cases h : W i l = 0
    · rw [h, zero_mul, zero_mul]
    · rw [ht l j (hmin l (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))]
  rw [mul_one, hWT, Matrix.sub_apply, ht i j hij, sub_self] at he
  exact (Finset.mem_filter.mp hj).2 he.symm

/-- Uniqueness holds throughout the slice. -/
theorem eq_of_lower_step_eq (hC : C.det ≠ 0) (hS : S.det ≠ 0) (hT : T.det ≠ 0)
    (hs : ∀ i j, a j ≤ a i → S i j = (1 : Mat r) i j)
    (ht : ∀ i j, a j ≤ a i → T i j = (1 : Mat r) i j)
    (he : ∀ p, step a (C * S) p = step a (C * T) p) : S = T := by
  have hsu := isUnit_iff_ne_zero.mpr hS
  have htu := isUnit_iff_ne_zero.mpr hT
  have h : S⁻¹ = T⁻¹ := by
    apply eq_of_step_eq hC (S.isUnit_nonsing_inv_det hsu).ne_zero
      (T.isUnit_nonsing_inv_det htu).ne_zero (inv_lower hS hs) (inv_lower hT ht)
    simpa only [S.nonsing_inv_nonsing_inv hsu, T.nonsing_inv_nonsing_inv htu] using he
  rw [← S.nonsing_inv_nonsing_inv hsu, h, T.nonsing_inv_nonsing_inv htu]

private theorem eq_steps (hS : S.det ≠ 0) (hT : T.det ≠ 0)
    (h : ∀ i j, a i < a j → (S⁻¹ * T) i j = 0) :
    ∀ p, step a S p = step a T p := by
  apply (flagMatch_eq_zero a hS hT).mp
  funext ⟨i, j⟩
  change (if a i < a j then (S.adjugate * T) i j else 0) = 0
  by_cases hij : a i < a j
  · rw [if_pos hij]
    have hh := h i j hij
    rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul] at hh
    exact (mul_eq_zero.mp hh).resolve_left (inv_ne_zero hS)
  · exact if_neg hij

variable (a)

noncomputable def sliceCoordinates (C B : Mat r) : Mat r := (eliminate a (C⁻¹ * B))⁻¹

theorem sliceCoordinates_self (hC : C.det ≠ 0) : sliceCoordinates a C C = 1 := by
  simp [sliceCoordinates, C.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hC)]

private theorem sliceCoordinates_plot {d : ℕ} {F : Vec d → Mat r}
    (ha : AnalyticAt ℂ F 0) (hc : F 0 = C) (hC : C.det ≠ 0) :
    AnalyticAt ℂ (sliceCoordinates a C ∘ F) 0 ∧
      ∀ᶠ t in 𝓝 0, let R := sliceCoordinates a C (F t)
        R.det ≠ 0 ∧ (∀ j k, a k ≤ a j → R j k = (1 : Mat r) j k) ∧
          ∀ p, step a (C * R) p = step a (F t) p := by
  have hf : ∀ i j, AnalyticAt ℂ (fun t => F t i j) 0 :=
    fun i => analyticAt_pi_iff.mp (analyticAt_pi_iff.mp ha i)
  let N := fun t => C⁻¹ * F t
  have hN : ∀ i j, AnalyticAt ℂ (fun t => N t i j) 0 :=
    analytic_mul_frame (A := fun _ => C⁻¹) (fun _ _ => analyticAt_const) hf
  have h₀ : N 0 = 1 := by simp only [N, hc, C.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hC)]
  let H := fun t => eliminate a (N t)
  obtain ⟨hH, he⟩ := analytic_eliminate a hN h₀
  have hd : (H 0).det ≠ 0 := by simp [H, h₀]
  constructor
  · change AnalyticAt ℂ (fun t i j => (H t)⁻¹ i j) 0
    exact analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr (analytic_inverse_frame hH hd i)
  · filter_upwards [he, (analytic_det_frame hH).continuousAt.eventually_ne hd,
      (analytic_det_frame hf).continuousAt.eventually_ne (hc.symm ▸ hC)] with t he hu ht
    have hU : IsUnit (H t).det := isUnit_iff_ne_zero.mpr hu
    have hi := ((H t).isUnit_nonsing_inv_det hU).ne_zero
    refine ⟨hi, inv_lower hu he.1, ?_⟩
    have hh : (C * (H t)⁻¹).det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero hC hi
    apply eq_steps hh ht
    rw [Matrix.mul_inv_rev, (H t).nonsing_inv_nonsing_inv hU, mul_assoc]
    exact he.2

private theorem sliceCoordinates_spec (hC : C.det ≠ 0) :
    AnalyticAt ℂ (sliceCoordinates a C) C ∧
      ∀ᶠ B in 𝓝 C, let R := sliceCoordinates a C B
        R.det ≠ 0 ∧ (∀ j k, a k ≤ a j → R j k = (1 : Mat r) j k) ∧
          ∀ p, step a (C * R) p = step a B p := by
  let e := (finBasis ℂ (Mat r)).equivFun.toContinuousLinearEquiv
  let F := fun t => C + e.symm t
  let g := fun B => e (B - C)
  have hf : AnalyticAt ℂ F 0 := analyticAt_const.add (e.symm.toContinuousLinearMap.analyticAt _)
  have hg : AnalyticAt ℂ g C :=
    (e.toContinuousLinearMap.analyticAt _).comp (analyticAt_id.sub analyticAt_const)
  have h₀ : g C = 0 := by simp [g]
  have hid (B : Mat r) : F (g B) = B := by simp [F, g]
  obtain ⟨ha, he⟩ := sliceCoordinates_plot a hf (by simp [F]) hC
  have ht : Tendsto g (𝓝 C) (𝓝 0) := by simpa only [h₀] using hg.continuousAt.tendsto
  constructor
  · simpa only [Function.comp_def, hid] using ha.comp_of_eq hg h₀
  · simpa only [hid] using ht.eventually he

theorem analytic_sliceCoordinates (hC : C.det ≠ 0) : AnalyticAt ℂ (sliceCoordinates a C) C :=
  (sliceCoordinates_spec a hC).1

theorem eventually_sliceCoordinates (hC : C.det ≠ 0) :
    ∀ᶠ B in 𝓝 C, let R := sliceCoordinates a C B
      R.det ≠ 0 ∧ (∀ j k, a k ≤ a j → R j k = (1 : Mat r) j k) ∧
        ∀ p, step a (C * R) p = step a B p :=
  (sliceCoordinates_spec a hC).2

end ZilberPink.Coordinates.LowerGauge
