import ZilberPink.DetectorTransport
import ZilberPink.FlagDerivativeBound
import ZilberPink.FlagMatch
import ZilberPink.LowerGauge

/-!
# A local rank bound from a filtered detecting tensor

Suppose the detector has a single weight in a splitting of the
central filtration. In the nearby frames it suffices to exclude
components of smaller weight. Row elimination then gives a local
holomorphic change of coordinates preserving the detector. Its
inverse lifts the moving flag into the group through the identity.
-/

namespace ZilberPink.Coordinates

open Filter Tensor
open scoped Topology

variable {r d : ℕ} {a : Fin r → ℤ} {G : Set (Mat r)} {w b : ℤ}
    {F : Vec d → Mat r} {B S T : Mat r}

theorem parabolicSpace_eq_of_step_eq (he : ∀ p, step a S p = step a B p) :
    parabolicSpace a S = parabolicSpace a B := by
  ext X
  change X ∈ parabolic a S ↔ X ∈ parabolic a B
  simp only [parabolic, he]

private def Upper (a : Fin r → ℤ) (T : Mat r) : Prop :=
  ∀ i j, a i < a j → T i j = 0

private theorem Upper.mul (hS : Upper a S) (hT : Upper a T) : Upper a (S * T) := by
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro l _
  by_cases h : a i < a l
  · rw [hS i l h, zero_mul]
  · rw [hT l j (lt_of_le_of_lt (le_of_not_gt h) hij), mul_zero]

private theorem upper_of_step (hB : B.det ≠ 0) (he : ∀ p, step a S p = step a B p) :
    Upper a (B⁻¹ * S) := by
  intro i j hij
  exact (mem_step_iff a B (isUnit_iff_ne_zero.mpr hB) _ _).mp
    ((he _).subset (column_mem_step a S j)) i hij.not_ge

private theorem step_eq_of_upper (hB : B.det ≠ 0) (hS : S.det ≠ 0) (h : Upper a (B⁻¹ * S)) :
    ∀ p, step a S p = step a B p := by
  have he : flagMatch a B S = 0 := by
    funext ⟨i, j⟩
    change (if a i < a j then (B.adjugate * S) i j else 0) = 0
    by_cases hij : a i < a j
    · rw [if_pos hij]
      have hh := h i j hij
      rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul] at hh
      exact (mul_eq_zero.mp hh).resolve_left (inv_ne_zero hB)
    · exact if_neg hij
  exact fun p => ((flagMatch_eq_zero a hB hS).mp he p).symm

private theorem Upper.vanishing_below {m k : ℕ} (hT : Upper a T) {v : Word r m k → ℂ}
    (hv : ∀ s, weight w a s < b → v s = 0) :
    ∀ s, weight w a s < b → (rho m k T).mulVec v s = 0 := by
  intro s hs
  apply Finset.sum_eq_zero
  intro t _
  change rho m k T s t * v t = 0
  by_cases ht : weight w a t < b
  · rw [hv t ht, mul_zero]
  · rw [rho_zero_of_weight_lt hT (hs.trans_le (le_of_not_gt ht)), zero_mul]

theorem RationalGroup.inv_mem (hG : RationalGroup G) (h : T ∈ G) : T⁻¹ ∈ G := by
  obtain ⟨T', ht, he, _⟩ := hG.inverse_mem T h
  rwa [Matrix.inv_eq_right_inv he]

/-- A lowering gauge is in the group if it leaves no lower
weights in the coordinates of the pure detecting tensor. -/
theorem Tensor.LineDetector.lower_gauge_mem (D : LineDetector G) {R : Mat r}
    (hB : B.det ≠ 0) (hu : (B * R * B⁻¹).det ≠ 0)
    (hr : ∀ i j, a j ≤ a i → R i j = (1 : Mat r) i j)
    (hv : ∀ s, weight w a s ≠ b → (rho D.m D.k B⁻¹).mulVec D.v s = 0)
    (hx : ∀ s, weight w a s < b → (rho D.m D.k R).mulVec ((rho D.m D.k B⁻¹).mulVec D.v) s = 0) :
    B * R * B⁻¹ ∈ G := by
  have hf := fixed_of_lowering hr hv hx
  apply (D.detects _).mpr
  refine ⟨hu, 1, one_ne_zero, ?_⟩
  rw [mul_assoc, rho_mul, rho_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hf,
    Matrix.mulVec_mulVec, ← rho_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hB),
    rho_one, Matrix.one_mulVec, one_smul]

/-- In the splitting basis the inverse lift is the identity
plus entries strictly lowering the filtration index. -/
theorem Tensor.LineDetector.exists_lower_gauge (D : LineDetector G) (hG : RationalGroup G)
    (hB : B.det ≠ 0) (hF : ∀ i j, AnalyticAt ℂ (fun t => F t i j) 0) (hF₀ : (F 0).det ≠ 0)
    (he : ∀ p, step a (F 0) p = step a B p)
    (hv : ∀ s, weight w a s ≠ b → (rho D.m D.k B⁻¹).mulVec D.v s = 0)
    (ht : ∀ᶠ t in 𝓝 0, ∀ s, weight w a s < b → (rho D.m D.k (F t)⁻¹).mulVec D.v s = 0) :
    ∃ R : Vec d → Mat r, (∀ i j, AnalyticAt ℂ (fun t => R t i j) 0) ∧ R 0 = 1 ∧
      ∀ᶠ t in 𝓝 0, (R t).det ≠ 0 ∧ (∀ i j, a j ≤ a i → R t i j = (1 : Mat r) i j) ∧
        B * R t * B⁻¹ ∈ G ∧ ∀ p, step a (F t) p = step a (B * (R t)⁻¹) p := by
  let N := fun t => B⁻¹ * F t * ((F 0)⁻¹ * B)
  let R := fun t => LowerGauge.eliminate a (N t)
  let U := fun t => B * R t * B⁻¹
  have huB := isUnit_iff_ne_zero.mpr hB
  have huF := isUnit_iff_ne_zero.mpr hF₀
  have hconst (C : Mat r) (i j) : AnalyticAt ℂ (fun _ : Vec d => C i j) 0 := analyticAt_const
  have hN : ∀ i j, AnalyticAt ℂ (fun t => N t i j) 0 :=
    analytic_mul_frame (analytic_mul_frame (hconst B⁻¹) hF) (hconst _)
  have hN₀ : N 0 = 1 := by
    simp only [N, mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ huF,
      Matrix.nonsing_inv_mul _ huB]
  obtain ⟨hR, hr⟩ := LowerGauge.analytic_eliminate a hN hN₀
  have hU : ∀ i j, AnalyticAt ℂ (fun t => U t i j) 0 :=
    analytic_mul_frame (analytic_mul_frame (hconst B) hR) (hconst B⁻¹)
  have hU₀ : U 0 = 1 := by simp [U, R, hN₀, Matrix.mul_nonsing_inv _ huB]
  have hdet : (U 0).det ≠ 0 := by simp [hU₀]
  refine ⟨R, hR, by simp [R, hN₀], ?_⟩
  filter_upwards [ht, hr, (analytic_det_frame hU).continuousAt.eventually_ne hdet,
    (analytic_det_frame hF).continuousAt.eventually_ne hF₀] with t ht hr hu hf
  have htri : Upper a (R t * B⁻¹ * F t) := by
    have eqn : R t * N t * (B⁻¹ * F 0) = R t * B⁻¹ * F t := by
      simp only [N, mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ huB,
        Matrix.nonsing_inv_mul _ huF, mul_one]
    rw [← eqn]
    exact Upper.mul hr.2 (upper_of_step hB he)
  have hx := htri.vanishing_below ht
  rw [Matrix.mulVec_mulVec, ← rho_mul, mul_assoc (R t * B⁻¹),
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hf), mul_one,
    rho_mul, ← Matrix.mulVec_mulVec] at hx
  have hUG : U t ∈ G := D.lower_gauge_mem hB hu hr.1 hv hx
  have hRdet : (R t).det ≠ 0 := fun hz => hG.det_ne hUG (by simp [U, Matrix.det_mul, hz])
  refine ⟨hRdet, hr.1, hUG, ?_⟩
  have hd : (B * (R t)⁻¹).det ≠ 0 := by
    rw [Matrix.det_mul]
    exact mul_ne_zero hB ((R t).isUnit_nonsing_inv_det (isUnit_iff_ne_zero.mpr hRdet)).ne_zero
  apply step_eq_of_upper hd hf
  rwa [Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hRdet)]

theorem Tensor.LineDetector.exists_triangular_lift (D : LineDetector G) (hG : RationalGroup G)
    (hB : B.det ≠ 0) (hF : ∀ i j, AnalyticAt ℂ (fun t => F t i j) 0) (hF₀ : (F 0).det ≠ 0)
    (he : ∀ p, step a (F 0) p = step a B p)
    (hv : ∀ s, weight w a s ≠ b → (rho D.m D.k B⁻¹).mulVec D.v s = 0)
    (ht : ∀ᶠ t in 𝓝 0, ∀ s, weight w a s < b → (rho D.m D.k (F t)⁻¹).mulVec D.v s = 0) :
    ∃ A : Vec d → Mat r, (∀ i j, AnalyticAt ℂ (fun t => A t i j) 0) ∧ A 0 = 1 ∧
      (∀ᶠ t in 𝓝 0, A t ∈ G) ∧
      ∀ᶠ t in 𝓝 0, ∀ i j, a i < a j → ((A t * F 0)⁻¹ * F t) i j = 0 := by
  obtain ⟨R, hR, h₀, hm⟩ := D.exists_lower_gauge hG hB hF hF₀ he hv ht
  let U := fun t => B * R t * B⁻¹
  have hconst (C : Mat r) (i j) : AnalyticAt ℂ (fun _ : Vec d => C i j) 0 := analyticAt_const
  have ha : ∀ i j, AnalyticAt ℂ (fun t => U t i j) 0 :=
    analytic_mul_frame (analytic_mul_frame (hconst B) hR) (hconst B⁻¹)
  have hz : U 0 = 1 := by simp [U, h₀, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hB)]
  refine ⟨fun t => (U t)⁻¹, analytic_inverse_frame ha (by simp [hz]), by simp [hz],
    hm.mono fun _ h => hG.inv_mem h.2.2.1, ?_⟩
  filter_upwards [hm] with t h
  have hd : (B * (R t)⁻¹).det ≠ 0 := by
    rw [Matrix.det_mul]
    exact mul_ne_zero hB ((R t).isUnit_nonsing_inv_det (isUnit_iff_ne_zero.mpr h.1)).ne_zero
  have htri := upper_of_step hd h.2.2.2
  rw [Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.1)] at htri
  change Upper a (((U t)⁻¹ * F 0)⁻¹ * F t)
  rw [Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hG.det_ne h.2.2.1))]
  have hh := (upper_of_step hF₀ (fun p => (he p).symm)).mul htri
  simpa only [U, mul_assoc] using hh

/-- The central splitting may differ from the central holomorphic
frame as long as it represents the same filtration. -/
theorem Tensor.LineDetector.rank_frameDerivative_le (D : LineDetector G) (hG : RationalGroup G)
    (hB : B.det ≠ 0) (hF : ∀ i j, AnalyticAt ℂ (fun t => F t i j) 0) (hF₀ : (F 0).det ≠ 0)
    (he : ∀ p, step a (F 0) p = step a B p)
    (hv : ∀ s, weight w a s ≠ b → (rho D.m D.k B⁻¹).mulVec D.v s = 0)
    (ht : ∀ᶠ t in 𝓝 0, ∀ s, weight w a s < b → (rho D.m D.k (F t)⁻¹).mulVec D.v s = 0) :
    Filtered.rank (parabolicSpace a B) (frameDerivative F).range ≤
      Filtered.rank (parabolicSpace a B) (lieSpace hG) := by
  obtain ⟨A, hA, ha, hg, hm⟩ := D.exists_triangular_lift hG hB hF hF₀ he hv ht
  rw [← parabolicSpace_eq_of_step_eq he]
  exact rank_frameDerivative_le_of_triangular_lift hG hF hF₀ hA ha hg hm

end ZilberPink.Coordinates
