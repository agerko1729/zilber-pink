import Mathlib.LinearAlgebra.Matrix.Kronecker
import ZilberPink.SPCone
import ZilberPink.TorusOperator

/-!
# Endomorphism coordinates

The pair of indices records the row and column of an endomorphism.
The matrix of a change of basis on these coordinates is its
Kronecker product with its inverse transpose.
-/

namespace ZilberPink.Coordinates.EndHodge

open Segre
open scoped Kronecker

variable {r : ℕ}

theorem exists_index (i : Fin (r * r)) : ∃ k l : Fin r, i = index k l := by
  obtain ⟨⟨k,l⟩, h⟩ := finProdFinEquiv.surjective i
  exact ⟨k, l, h.symm⟩

def label (a : Fin r → ℤ) (k : Fin (r * r)) : ℤ :=
  a (finProdFinEquiv.symm k).1 - a (finProdFinEquiv.symm k).2

@[simp] theorem label_index (a : Fin r → ℤ) (i j : Fin r) : label a (index i j) = a i - a j := by
  simp [label, index]

section

variable {K : Type*} [CommRing K] (A B C D : Matrix (Fin r) (Fin r) K)

def pair : Matrix (Fin (r * r)) (Fin (r * r)) K :=
  (A ⊗ₖ B.transpose).submatrix finProdFinEquiv.symm finProdFinEquiv.symm

@[simp] theorem pair_index (i j k l : Fin r) : pair A B (index i j) (index k l) = A i k * B l j := by
  simp [pair, index]

theorem pair_one : pair (r := r) (K := K) 1 1 = 1 := by
  rw [pair, Matrix.transpose_one, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

theorem pair_mul : pair A B * pair C D = pair (A * C) (D * B) := by
  unfold pair
  rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.transpose_mul]

theorem pair_map {L : Type*} [CommRing L] (f : K →+* L) :
    (pair A B).map f = pair (A.map f) (B.map f) := by
  ext i j
  exact map_mul f _ _

theorem pair_transpose : (pair A B).transpose = pair A.transpose B.transpose := rfl

end

noncomputable def action (A : Mat r) : Mat (r * r) := pair A A⁻¹

@[simp] theorem action_index (A : Mat r) (i j k l : Fin r) :
    action A (index i j) (index k l) = A i k * A⁻¹ l j := pair_index ..

@[simp] theorem action_one : action (1 : Mat r) = 1 := by rw [action, inv_one, pair_one]

theorem action_mul (A B : Mat r) : action (A * B) = action A * action B := by
  simp only [action, Matrix.mul_inv_rev, pair_mul]

theorem action_det_ne {A : Mat r} (hA : A.det ≠ 0) : (action A).det ≠ 0 := by
  have he : action A * action A⁻¹ = 1 := by
    rw [← action_mul, A.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hA), action_one]
  intro h
  have hh := congrArg Matrix.det he
  simp only [Matrix.det_mul, h, zero_mul, Matrix.det_one, zero_ne_one] at hh

theorem action_inv {A : Mat r} (hA : A.det ≠ 0) : action A⁻¹ = (action A)⁻¹ := by
  symm
  apply Matrix.inv_eq_right_inv
  rw [← action_mul, A.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hA), action_one]

theorem map_inv {K L : Type*} [Field K] [Field L] (f : K →+* L)
    {A : Matrix (Fin r) (Fin r) K} (hA : A.det ≠ 0) : (A⁻¹).map f = (A.map f)⁻¹ := by
  symm
  apply Matrix.inv_eq_right_inv
  rw [← Matrix.map_mul, A.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hA)]
  simp

theorem action_map_hom (f : ℂ →+* ℂ) {A : Mat r} (hA : A.det ≠ 0) :
    action (A.map f) = (action A).map f := by
  simp only [action, pair_map, map_inv f hA]

theorem action_map (σ : ℂ ≃+* ℂ) {A : Mat r} (hA : A.det ≠ 0) :
    action (A.map σ) = (action A).map σ := action_map_hom σ.toRingHom hA

theorem action_transpose (A : Mat r) : action A.transpose = (action A).transpose := by
  simp only [action, pair_transpose, Matrix.transpose_nonsing_inv]

theorem action_torusOperator (w : ℤ) (a : Fin r → ℤ) {B : Mat r} (hB : B.det ≠ 0)
    {z : ℂ} (hz : z ≠ 0) :
    action (torusOperator w a B z) = torusOperator 0 (label a) (action B) z := by
  let d := fun j => z ^ a j * (star z) ^ (w - a j)
  have hs := star_ne_zero.mpr hz
  have hd : (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i => (d i)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    exact mul_inv_cancel₀ (mul_ne_zero (zpow_ne_zero _ hz) (zpow_ne_zero _ hs))
  have he : action (Matrix.diagonal d) =
      Matrix.diagonal (fun i => z ^ label a i * (star z) ^ (0 - label a i)) := by
    ext u v
    obtain ⟨i,j,rfl⟩ := exists_index u
    obtain ⟨k,l,rfl⟩ := exists_index v
    rw [action_index, hd]
    by_cases h : i = k
    · subst k
      by_cases h' : j = l
      · subst l
        simp only [Matrix.diagonal_apply_eq, label_index, d]
        rw [zero_sub, neg_sub, zpow_sub₀ hz, show a j - a i = (w - a i) - (w - a j) by omega,
          zpow_sub₀ hs (w - a i) (w - a j), div_mul_div_comm, div_eq_mul_inv]
      · simp [Matrix.diagonal, index, h', Ne.symm h']
    · simp [Matrix.diagonal, index, h]
  change action (B * Matrix.diagonal d * B⁻¹) = _
  rw [action_mul, action_mul, he, action_inv hB]
  rfl

end ZilberPink.Coordinates.EndHodge
