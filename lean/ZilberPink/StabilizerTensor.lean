import ZilberPink.BilinearWord
import ZilberPink.HodgeBases
import ZilberPink.Similitude

/-!
# Testing commutation with the point group

Use a single integral multiple of the inverse polarization to encode
a family of integral endomorphisms as bilinear tensors. They have
circle weight zero exactly when all the endomorphisms commute with
the point group.
-/

namespace ZilberPink.Coordinates.Tensor

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {B : Mat r}
  {Q : Matrix (Fin r) (Fin r) ℚ}

private theorem exists_dual (hn : Q.det ≠ 0) :
    ∃ P : Mat r, FixedSpan.Integral P ∧ IsUnit P ∧ ∀ T ∈ similitudeGroup Q,
      ∃ c : ℂ, c ≠ 0 ∧ T * P * T.transpose = c • P := by
  let f := (algebraMap ℚ ℂ).mapMatrix (m := Fin r)
  let N := f Q
  let R := f Q⁻¹
  have hu := isUnit_iff_ne_zero.mpr hn
  have hr : R * N = 1 := by rw [show R * N = f (Q⁻¹ * Q) by rw [map_mul], Q.nonsing_inv_mul hu, map_one]
  have hN : IsUnit N := ((Matrix.isUnit_iff_isUnit_det Q).mpr hu).map f
  obtain ⟨d, hd, hi⟩ := FixedSpan.clear (v := R) (fun i j => ⟨Q⁻¹ i j, rfl⟩)
  have hd' : IsUnit (d • R) := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    rw [Matrix.det_smul]
    have hR := congrArg Matrix.det hr
    rw [Matrix.det_mul, Matrix.det_one] at hR
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ hd) (left_ne_zero_of_mul_eq_one hR))
  refine ⟨d • R, hi, hd', ?_⟩
  rintro T ⟨ht, c, hc, he⟩
  change T.transpose * N * T = c • N at he
  have ht' := (Matrix.isUnit_iff_isUnit_det T).mpr (isUnit_iff_ne_zero.mpr ht)
  have h : T * R * T.transpose = c • R := by
    apply (hN.mul ht').mul_right_cancel
    rw [mul_assoc (T * R), ← mul_assoc T.transpose, he, mul_smul_comm, mul_assoc, hr,
      mul_one, smul_mul_assoc, ← mul_assoc, hr, one_mul]
  exact ⟨c, hc, by rw [mul_smul_comm, smul_mul_assoc, h, smul_comm]⟩

private theorem balanced_of_eigen (hB : Polarized w a Q B) {v : Word r 2 1 → ℂ}
    (hv : IntegralVec v)
    (he : ∀ T ∈ pointGroup w a B, ∃ c : ℂ, c ≠ 0 ∧ (rho 2 1 T).mulVec v = c • v) :
    Balanced w a B v := by
  by_cases hn : v = 0
  · simp [hn, Balanced]
  let G := {T : Mat r | T.det ≠ 0 ∧ ∃ c : ℂ, c ≠ 0 ∧ (rho 2 1 T).mulVec v = c • v}
  let D : LineDetector G := ⟨2, 1, v, hv, hn, fun _ => Iff.rfl⟩
  exact D.balanced_of_torus hB fun T ht =>
    ⟨torus_invertible w a B hB.basis ht, he T (torus_le_pointGroup w a B ht)⟩

private theorem integral_mul_word {P : Mat r} (hP : FixedSpan.Integral P)
    {E : Slot r 2 → Mat r} (hi : ∀ c, FixedSpan.Integral (E c)) :
    IntegralVec (bilinearWord (fun c => E c * P)) := by
  apply integral_bilinearWord
  intro c i j
  have hj : IntegralVec (P.col j) := fun k => hP k j
  exact hj.mulVec (hi c) i

private theorem homogeneous_bilinearWord (A : Slot r 2 → Mat r) :
    HomogeneousWeight w (w * 2) (bilinearWord A) := by
  intro s hs
  rw [degree_of_bilinearWord hs]
  rfl

/-- The bound is the same for every family of integral isometries.
No frame or base point enters its choice. -/
theorem exists_commutation_code (hn : Q.det ≠ 0) :
    ∃ (P : Mat r) (K : ℕ), IsUnit P ∧ ∀ E : Slot r 2 → Mat r, (∀ c, FixedSpan.Integral (E c)) →
      (∀ c v u, pairing Q ((E c).mulVec v) ((E c).mulVec u) = pairing Q v u) →
      let v := bilinearWord (fun c => E c * P)
      IntegralVec v ∧ (pair 2 1 Q v v).re ≤ K ∧
        ∀ (w : ℤ) (a : Fin r → ℤ) (B : Mat r), Polarized w a Q B →
          (Balanced w a B v ↔ ∀ T ∈ pointGroup w a B, ∀ c, Commute T (E c)) := by
  obtain ⟨P, hP, hu, he⟩ := exists_dual hn
  let u := bilinearWord (fun _ => P)
  obtain ⟨K, hK⟩ := exists_nat_ge (pair 2 1 Q u u).re
  refine ⟨P, K, hu, fun E hi hQ => ?_⟩
  let v := bilinearWord (fun c => E c * P)
  have hv := integral_mul_word hP hi
  refine ⟨hv, ?_, fun w a B hB => ?_⟩
  · rw [show pair 2 1 Q v v = pair 2 1 Q u u from pair_bilinearWord_of_isometry P E hQ]
    exact hK
  have hu' : u ∈ hodgeVectors w a B 2 1 (w * 2) := by
    have hi' : IntegralVec u := integral_bilinearWord fun _ => hP
    refine ⟨hi', balanced_of_eigen hB hi' ?_, homogeneous_bilinearWord _⟩
    intro T hT
    obtain ⟨c, hc, he'⟩ := he T (pointGroup_le_similitudeGroup hB hT)
    refine ⟨c, hc, ?_⟩
    simp only [u, bilinearWord_mulVec, he', bilinearWord_smul]
  constructor
  · intro hb T ht j
    have hh : ∀ i, ![u, v] i ∈ hodgeVectors w a B 2 1 (w * 2) := by
      intro i
      fin_cases i
      · exact hu'
      · exact ⟨hv, hb, homogeneous_bilinearWord _⟩
    obtain ⟨c, _, hc⟩ := common_scalar_of_hodgeVectors hB.basis hh T ht
    have h₁ : (rho 2 1 T).mulVec u = c • u := hc 0
    have h₂ : (rho 2 1 T).mulVec v = c • v := hc 1
    simp only [u, v, bilinearWord_mulVec, ← bilinearWord_smul] at h₁ h₂
    have h₃ := congrFun (bilinearWord_injective h₁) j
    have h₄ := congrFun (bilinearWord_injective h₂) j
    have hunit : IsUnit T.transpose := by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
      exact isUnit_iff_ne_zero.mpr (pointGroup_le_similitudeGroup hB ht).1
    change T * E j = E j * T
    apply (hu.mul hunit).mul_right_cancel
    calc
      T * E j * (P * T.transpose) = T * (E j * P) * T.transpose := by simp only [mul_assoc]
      _ = c • (E j * P) := h₄
      _ = E j * (T * P * T.transpose) := by rw [h₃, mul_smul_comm]
      _ = E j * T * (P * T.transpose) := by simp only [mul_assoc]
  · intro h
    apply balanced_of_eigen hB hv
    intro T ht
    obtain ⟨c, hc, he'⟩ := he T (pointGroup_le_similitudeGroup hB ht)
    refine ⟨c, hc, ?_⟩
    rw [bilinearWord_mulVec, ← bilinearWord_smul]
    apply congrArg bilinearWord
    funext j
    rw [← mul_assoc T, (h _ ht j).eq, mul_assoc (E j), mul_assoc (E j), he', mul_smul_comm]

/-- The bound is the same for every family of integral isometries.
No frame or base point enters its choice. -/
theorem exists_commutation_word (hn : Q.det ≠ 0) :
    ∃ K : ℕ, ∀ E : Slot r 2 → Mat r, (∀ c, FixedSpan.Integral (E c)) →
      (∀ c v u, pairing Q ((E c).mulVec v) ((E c).mulVec u) = pairing Q v u) →
      ∃ v : Word r 2 1 → ℂ, IntegralVec v ∧ (pair 2 1 Q v v).re ≤ K ∧
        ∀ (w : ℤ) (a : Fin r → ℤ) (B : Mat r), Polarized w a Q B →
          (Balanced w a B v ↔ ∀ T ∈ pointGroup w a B, ∀ c, Commute T (E c)) := by
  obtain ⟨P,K,_,hP⟩ := exists_commutation_code hn
  exact ⟨K,fun E hi hQ => ⟨_,hP E hi hQ⟩⟩

end ZilberPink.Coordinates.Tensor
