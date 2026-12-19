import ZilberPink.RTHodge
import ZilberPink.ENWeightZero

/-!
# Isolating the graded part of a frame by rotation

A finite linear combination of circle evaluations detects
equality of two indices from the prescribed list. Its coefficients
depend only on the list, independently of the pointwise frames.
-/

namespace ZilberPink.Coordinates.HodgeRotation

variable {r : ℕ} (a : Fin r → ℤ)

private noncomputable def ratio (z : ℂ) (hz : z ≠ 0) : Circle :=
  ⟨z / star z, by
    change z / star z ∈ Metric.sphere (0 : ℂ) 1
    rw [Metric.mem_sphere, dist_zero_right, norm_div, norm_star, div_self (norm_ne_zero_iff.mpr hz)]⟩

theorem character_injective {p q : ℤ}
    (h : ∀ z : Circle, (z : ℂ)^p = (z : ℂ)^q) : p = q :=
  torus_character_injective (fun z hz => h (ratio z hz))

private theorem interpolate : ∃ n, ∃ (z : Fin n → Circle) (c : Fin n → ℂ),
    ∀ i j, ∑ k, c k * (z k : ℂ) ^ (a j - a i) = if a i = a j then 1 else 0 := by
  let f := fun u : Fin r × Fin r => (a u.2 - a u.1).natAbs
  let b := Finset.univ.sup f
  obtain ⟨n, z, c, hz, hc⟩ := torus_interpolation (b+1)
  let w := fun k => ratio (z k) (hz k)
  refine ⟨n, w, fun k => c k * ((w k : ℂ)⁻¹ - 1), fun i j => ?_⟩
  let d := a j - a i
  have hb : d.natAbs ≤ b := Finset.le_sup (f := f) (Finset.mem_univ (i,j))
  have hp := hc (d-1) (by omega) (by omega)
  have hq := hc d (by omega) (by omega)
  change ∑ k, c k * (w k : ℂ) ^ (d-1) = _ at hp
  change ∑ k, c k * (w k : ℂ) ^ d = _ at hq
  calc
    _ = ∑ k, (c k * (w k : ℂ) ^ (d-1) - c k * (w k : ℂ) ^ d) := by
      apply Finset.sum_congr rfl
      intro k _
      change c k * ((w k : ℂ)⁻¹ - 1) * (w k : ℂ)^d = _
      rw [zpow_sub₀ (w k).coe_ne_zero d 1, zpow_one, div_eq_mul_inv]
      ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, hp, hq]
      split_ifs <;> first | omega | simp

/-- Project each column of `A` onto its assigned piece in `H`
by a fixed linear combination of rotation operators. -/
theorem exists_graded_projection : ∃ n, ∃ (z : Fin n → Circle) (D : Fin n → Mat r),
    ∀ (H : Mat r), H.det ≠ 0 → ∀ (A : Mat r) i j,
      (H⁻¹ * ∑ k, matrix a H (z k) * (A * D k)) i j =
        if a i = a j then (H⁻¹ * A) i j else 0 := by
  obtain ⟨n, z, c, hc⟩ := interpolate a
  let D := fun k => Matrix.diagonal (fun j => c k * (z k : ℂ)^a j)
  refine ⟨n, z, D, fun H hH A i j => ?_⟩
  have he (k) : (H⁻¹ * (matrix a H (z k) * (A * D k))) i j =
      c k * (z k : ℂ) ^ (a j - a i) * (H⁻¹ * A) i j := by
    simp only [matrix, mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr hH)]
    rw [Matrix.diagonal_mul, ← mul_assoc H⁻¹, show D k = _ from rfl, Matrix.mul_diagonal,
      sub_eq_add_neg, zpow_add₀ (z k).coe_ne_zero]
    ring
  rw [Finset.mul_sum, Matrix.sum_apply]
  simp only [he, ← Finset.sum_mul, hc, ite_mul, one_mul, zero_mul]

variable {a} {H F : Mat r}

theorem rotate_columns (hH : H.det ≠ 0)
    (hf : ∀ i j, a i ≠ a j → (H⁻¹ * F) i j = 0) (z : Circle) :
    matrix a H z * F = F * Matrix.diagonal (fun j => (z : ℂ)^(-a j)) := by
  let D := Matrix.diagonal (fun j => (z : ℂ)^(-a j))
  have he : D * (H⁻¹ * F) = (H⁻¹ * F) * D := by
    ext i j
    simp only [D, Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases h : a i = a j
    · rw [h, mul_comm]
    · rw [hf _ _ h, mul_zero, zero_mul]
  change H * D * H⁻¹ * F = F * D
  rw [mul_assoc, mul_assoc, he, ← mul_assoc, ← mul_assoc, H.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hH), one_mul]

theorem shift_entries (hH : H.det ≠ 0) (k : ℤ)
    (hf : ∀ z : Circle, matrix a H z * F = (z : ℂ)^k • (F * Matrix.diagonal (fun j => (z : ℂ)^(-a j))))
    {i j : Fin r} (hij : a i + k ≠ a j) : (H⁻¹ * F) i j = 0 := by
  by_contra hn
  have he : -a i = k + -a j := by
    apply character_injective
    intro z
    apply mul_right_cancel₀ hn
    have h := congrArg (fun U => (H⁻¹ * U) i j) (hf z)
    simp only [matrix, mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr hH),
      mul_smul_comm, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_mul] at h
    rw [← mul_assoc H⁻¹, Matrix.mul_diagonal] at h
    rw [zpow_add₀ z.coe_ne_zero, h, mul_assoc]
    ac_rfl
  omega

end ZilberPink.Coordinates.HodgeRotation
