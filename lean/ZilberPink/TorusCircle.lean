import ZilberPink.TorusOperator

/-!
# Recovering the torus from its unit circle and the weight
-/

namespace ZilberPink.Coordinates

variable {r : ℕ} {G : Set (Mat r)} (w : ℤ) (a : Fin r → ℤ)

theorem RationalGroup.det_ne (hG : RationalGroup G) {T : Mat r} (h : T ∈ G) :
    T.det ≠ 0 := by
  obtain ⟨F, he⟩ := hG.equations
  rw [he] at h
  exact h.1

/-- Rational equations are stable under complex conjugation. -/
theorem RationalGroup.conj_mem (hG : RationalGroup G) {T : Mat r} (h : T ∈ G) :
    T.map (starRingEnd ℂ) ∈ G := by
  let s := starRingEnd ℂ
  have he : s.comp (algebraMap ℚ ℂ) = algebraMap ℚ ℂ := by ext; simp [s]
  obtain ⟨F, hf⟩ := hG.equations
  rw [hf] at h ⊢
  constructor
  · have hd := (starRingEnd ℂ).map_det T
    change ((starRingEnd ℂ).mapMatrix T).det ≠ 0
    rw [← hd]
    simpa using h.1
  · intro p hp
    have hh := congrArg s (h.2 p hp)
    rw [MvPolynomial.eval₂_comp_left, he, map_zero] at hh
    exact hh

theorem torusOperator_mul (B : Mat r) (hB : B.det ≠ 0) (x y : ℂ) :
    torusOperator w a B (x * y) = torusOperator w a B x * torusOperator w a B y := by
  let D := fun z : ℂ => Matrix.diagonal (fun j => z ^ a j * (star z) ^ (w - a j))
  have he : D (x * y) = D x * D y := by
    unfold D
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext j
    simp only [star_mul, mul_zpow]
    ac_rfl
  change B * D (x * y) * B⁻¹ = B * D x * B⁻¹ * (B * D y * B⁻¹)
  rw [he]
  simp only [mul_assoc]
  rw [← mul_assoc B⁻¹, B.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hB), one_mul]

theorem torusOperator_real (B : Mat r) (hB : B.det ≠ 0) (x : ℝ) (hx : x ≠ 0) :
    torusOperator w a B x = (x : ℂ) ^ w • (1 : Mat r) := by
  symm
  apply (torusOperator_iff w a B hB _ _).mpr
  intro i j
  have ht : (x : ℂ) ≠ 0 := by exact_mod_cast hx
  simp only [smul_mul_assoc, one_mul, Matrix.smul_apply, smul_eq_mul,
    Complex.star_def, Complex.conj_ofReal, mul_assoc, ← zpow_add₀ ht]
  rw [show a j + (w - a j) = w by omega, mul_comm]

theorem torus_le_of_circle {B D : Mat r} (hB : B.det ≠ 0) (hD : D.det ≠ 0)
    (hG : RationalGroup G) (hT : hodgeTorus w a B ⊆ G)
    (hcircle : ∀ t : ℂ, t ≠ 0 → star t = t⁻¹ → torusOperator w a D t ∈ G) :
    hodgeTorus w a D ⊆ G := by
  rw [hodgeTorus_eq_range w a D hD]
  rintro _ ⟨⟨z, hz⟩, rfl⟩
  have hx : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hc : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast hx
  let t := z / (‖z‖ : ℂ)
  have ht : t ≠ 0 := div_ne_zero hz hc
  have hu : ‖t‖ = 1 := by simp [t, hx]
  have hs : star t = t⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [mul_comm, Complex.star_def, Complex.mul_conj, ← Complex.sq_norm, hu]
    simp
  have hm := hT (torusOperator_mem w a B hB hc)
  rw [torusOperator_real w a B hB _ hx, ← torusOperator_real w a D hD _ hx] at hm
  change torusOperator w a D z ∈ G
  have he := hG.mul_mem _ (hcircle t ht hs) _ hm
  rwa [← torusOperator_mul w a D hD, show t * (‖z‖ : ℂ) = z from div_mul_cancel₀ _ hc] at he

end ZilberPink.Coordinates
