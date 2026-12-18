import ZilberPink.DomainBound
import ZilberPink.TorusOperator
import ZilberPink.Interpolation

/-!
# The projector onto negative adjoint weights

A single finite linear combination of torus conjugations works for
all flags with the given Hodge numbers. Its kernel is the parabolic,
and it preserves every subspace stable under those conjugations.
-/

namespace ZilberPink.Coordinates

variable {r : ℕ}

/-- Multiply on both sides by fixed matrices. -/
noncomputable def sandwich (A C : Mat r) : Mat r →ₗ[ℂ] Mat r where
  toFun T := A * T * C
  map_add' _ _ := by simp [mul_add, add_mul]
  map_smul' _ _ := by simp

theorem sandwich_inj {B : Mat r} (hu : IsUnit B.det) :
    Function.Injective (sandwich B⁻¹ B) := by
  have h (T : Mat r) : B * (sandwich B⁻¹ B T) * B⁻¹ = T := by
    change B * (B⁻¹ * T * B) * B⁻¹ = T
    rw [← mul_assoc, ← mul_assoc, B.mul_nonsing_inv hu, one_mul,
      mul_assoc, B.mul_nonsing_inv hu, mul_one]
  intro X Y he
  rw [← h X, ← h Y, he]

variable (w : ℤ) (a : Fin r → ℤ) (B : Mat r)

/-- Action on endomorphisms by the Hodge torus. -/
noncomputable def adjointAction (z : ℂ) : Mat r →ₗ[ℂ] Mat r :=
  sandwich (torusOperator w a B z) (torusOperator w a B z⁻¹)

private theorem char_ratio (p q : ℤ) {z : ℂ} (hz : z ≠ 0) :
    (z ^ p * (star z) ^ (w - p)) * (z⁻¹ ^ q * (star z⁻¹) ^ (w - q)) =
      (z / star z) ^ (p - q) := by
  have hs : star z ≠ 0 := by simpa using hz
  rw [star_inv₀, inv_zpow, inv_zpow, div_zpow, div_eq_mul_inv, ← zpow_neg,
    ← zpow_neg, ← zpow_neg, mul_mul_mul_comm, ← zpow_add₀ hz, ← zpow_add₀ hs]
  rw [show p + -q = p - q by omega, show w - p + -(w - q) = -(p - q) by omega]

theorem adjoint_entry (hu : IsUnit B.det) {z : ℂ} (hz : z ≠ 0)
    (T : Mat r) (i j : Fin r) :
    sandwich B⁻¹ B (adjointAction w a B z T) i j =
      (z / star z) ^ (a i - a j) * sandwich B⁻¹ B T i j := by
  let D := fun (v : ℂ) => Matrix.diagonal (fun k => v ^ a k * (star v) ^ (w - a k))
  have h : sandwich B⁻¹ B (adjointAction w a B z T) =
      D z * (sandwich B⁻¹ B T) * D z⁻¹ := by
    change B⁻¹ * (B * D z * B⁻¹ * T * (B * D z⁻¹ * B⁻¹)) * B =
      D z * (B⁻¹ * T * B) * D z⁻¹
    simp only [mul_assoc, B.nonsing_inv_mul hu, mul_one]
    rw [← mul_assoc, B.nonsing_inv_mul hu, one_mul]
  rw [h]
  simp only [D, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rw [mul_right_comm, char_ratio w _ _ hz]

theorem adjoint_one (hu : IsUnit B.det) {z : ℂ} (hz : z ≠ 0) :
    adjointAction w a B z 1 = 1 := by
  apply sandwich_inj hu
  have he : sandwich B⁻¹ B 1 = 1 := by
    change B⁻¹ * 1 * B = 1
    rw [mul_one, B.nonsing_inv_mul hu]
  ext i j
  rw [adjoint_entry w a B hu hz, he]
  by_cases h : i = j
  · subst j; simp
  · simp [h]

/-- Weights for taking the negative part in an adapted frame. -/
structure Weights (a : Fin r → ℤ) where
  n : ℕ
  z : Fin n → ℂ
  c : Fin n → ℂ
  valid : ∀ k, z k ≠ 0
  cutoff : ∀ i j, ∑ k, c k * (z k / star (z k)) ^ (a i - a j) =
    if a i < a j then 1 else 0

theorem exists_weights : Nonempty (Weights a) := by
  let f := fun ij : Fin r × Fin r => (a ij.1 - a ij.2).natAbs
  let b := Finset.univ.sup f
  obtain ⟨n, z, c, hz, he⟩ := torus_interpolation b
  refine ⟨⟨n, z, c, hz, fun i j => ?_⟩⟩
  have h : (a i - a j).natAbs ≤ b := Finset.le_sup (f := f) (Finset.mem_univ (i, j))
  simpa only [sub_neg] using he (a i - a j) (by omega) (by omega)

variable {a} (W : Weights a)

/-- Project to the sum of the filtration-lowering pieces. -/
noncomputable def negative : Mat r →ₗ[ℂ] Mat r :=
  ∑ k, W.c k • adjointAction w a B (W.z k)

theorem negative_apply (T : Mat r) :
    negative w B W T = ∑ k, W.c k • adjointAction w a B (W.z k) T := by
  simp [negative]

theorem negative_entry (hu : IsUnit B.det) (T : Mat r) (i j : Fin r) :
    sandwich B⁻¹ B (negative w B W T) i j =
      if a i < a j then sandwich B⁻¹ B T i j else 0 := by
  rw [negative_apply, map_sum]
  simp only [map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    adjoint_entry w a B hu (W.valid _), ← mul_assoc, ← Finset.sum_mul, W.cutoff,
    ite_mul, one_mul, zero_mul]

theorem negative_idempotent (hu : IsUnit B.det) (T : Mat r) :
    negative w B W (negative w B W T) = negative w B W T := by
  apply sandwich_inj hu
  ext i j
  simp only [negative_entry w B W hu]
  split <;> rfl

theorem negative_zero (hu : IsUnit B.det) (T : Mat r) :
    negative w B W T = 0 ↔ T ∈ parabolic a B := by
  rw [← lowerCoordinates_eq_zero_iff a B T hu]
  constructor
  · intro h
    funext ij
    have hij : a ij.val.1 < a ij.val.2 := (Finset.mem_filter.mp ij.prop).2
    have he := negative_entry w B W hu T ij.val.1 ij.val.2
    rw [if_pos hij, h, map_zero] at he
    exact he.symm
  · intro h
    apply sandwich_inj hu
    ext i j
    rw [negative_entry w B W hu, map_zero]
    by_cases hij : a i < a j
    · rw [if_pos hij]
      exact congrFun h ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩
    · rw [if_neg hij]
      rfl

end ZilberPink.Coordinates
