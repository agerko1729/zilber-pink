import ZilberPink.HodgeProductCharacter

/-!
# Tensor products of pure Hodge structures

The scalar characters multiply and the positive Weil forms
combine by Kronecker product in the ordered pair of bases.
-/

namespace ZilberPink.Coordinates.HodgeProduct

noncomputable section
open Segre
variable {r s : ℕ}

open scoped Kronecker

theorem exists_index (u : Fin (r*s)) : ∃ i : Fin r, ∃ j : Fin s, u = index i j := by
  obtain ⟨⟨i,j⟩, h⟩ := finProdFinEquiv.surjective u
  exact ⟨i,j,h.symm⟩

def label (a : Fin r → ℤ) (b : Fin s → ℤ) (u : Fin (r*s)) : ℤ :=
  a (finProdFinEquiv.symm u).1 + b (finProdFinEquiv.symm u).2

@[simp] theorem label_index (a : Fin r → ℤ) (b : Fin s → ℤ) (i : Fin r) (j : Fin s) :
    label a b (index i j) = a i + b j := by simp [label, index]

section

variable {K : Type*} [CommRing K] (A C : Matrix (Fin r) (Fin r) K) (B D : Matrix (Fin s) (Fin s) K)

def box : Matrix (Fin (r*s)) (Fin (r*s)) K :=
  (A ⊗ₖ B).submatrix finProdFinEquiv.symm finProdFinEquiv.symm

@[simp] theorem box_index (i k : Fin r) (j l : Fin s) :
    box A B (index i j) (index k l) = A i k * B j l := by simp [box, index]

theorem box_one : box (r:=r) (s:=s) (K:=K) 1 1 = 1 := by
  rw [box, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

theorem box_mul : box A B * box C D = box (A*C) (B*D) := by
  unfold box
  rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul]

theorem box_transpose : (box A B).transpose = box A.transpose B.transpose := rfl

theorem box_map {L : Type*} [CommRing L] (f : K →+* L) :
    (box A B).map f = box (A.map f) (B.map f) := Matrix.ext fun _ _ => map_mul f _ _

theorem box_smul (x y : K) : box (x • A) (y • B) = (x*y) • box A B :=
  Matrix.ext fun _ _ => mul_mul_mul_comm _ _ _ _

end

section

variable {K : Type*} [Field K] {A : Matrix (Fin r) (Fin r) K} {B : Matrix (Fin s) (Fin s) K}

theorem box_right_inv (hA : A.det ≠ 0) (hB : B.det ≠ 0) : box A B * box A⁻¹ B⁻¹ = 1 := by
  rw [box_mul, A.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hA), B.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hB),box_one]

theorem box_det_ne (hA : A.det ≠ 0) (hB : B.det ≠ 0) : (box A B).det ≠ 0 := by
  intro hn
  have h := congrArg Matrix.det (box_right_inv hA hB)
  simp only [Matrix.det_mul,hn,zero_mul,Matrix.det_one,zero_ne_one] at h

theorem box_inv (hA : A.det ≠ 0) (hB : B.det ≠ 0) : (box A B)⁻¹ = box A⁻¹ B⁻¹ :=
  Matrix.inv_eq_right_inv (box_right_inv hA hB)

end

variable {A : Mat r} {B : Mat s}

theorem torus_box (w t : ℤ) (a : Fin r → ℤ) (b : Fin s → ℤ)
    (hA : A.det ≠ 0) (hB : B.det ≠ 0) {z : ℂ} (hz : z ≠ 0) :
    torusOperator (w+t) (label a b) (box A B) z = box (torusOperator w a A z) (torusOperator t b B z) := by
  symm
  apply (torusOperator_iff _ _ _ (box_det_ne hA hB) z _).mpr
  intro u v
  obtain ⟨i,j,rfl⟩ := exists_index u
  obtain ⟨k,l,rfl⟩ := exists_index v
  rw [box_mul,box_index,box_index,label_index,(torusOperator_iff w a A hA z _).mp rfl,
    (torusOperator_iff t b B hB z _).mp rfl]
  simp only [mul_assoc]
  have he := chi_mul w t (a k) (b l) hz
  unfold chi at he
  rw [← he]
  ring

open scoped ComplexOrder

theorem polarized {w t : ℤ} {a : Fin r → ℤ} {b : Fin s → ℤ}
    {P : Matrix (Fin r) (Fin r) ℚ} {Q : Matrix (Fin s) (Fin s) ℚ}
    (hA : Polarized w a P A) (hB : Polarized t b Q B) :
    Polarized (w+t) (label a b) (box P Q) (box A B) := by
  refine polarized_of_torus (box_det_ne hA.basis hB.basis) (box_det_ne hA.nondegenerate hB.nondegenerate) ?_ ?_ ?_ ?_
  · intro u v
    obtain ⟨i,j,rfl⟩ := exists_index u
    obtain ⟨k,l,rfl⟩ := exists_index v
    rw [box_index,box_index,hA.parity i k,hB.parity j l,zpow_add₀ (by norm_num : (-1 : ℚ) ≠ 0)]
    ring
  · intro z hz
    rw [torus_box _ _ _ _ hA.basis hB.basis hz,box_map,torusOperator_conj hA,torusOperator_conj hB]
  · intro z hz
    rw [torus_box _ _ _ _ hA.basis hB.basis hz,box_map,box_transpose,box_mul,box_mul,
      hA.torusOperator_pull hz,hB.torusOperator_pull hz,box_smul,zpow_add₀ hz,zpow_add₀ (star_ne_zero.mpr hz),
      mul_mul_mul_comm]
  · rw [torus_box _ _ _ _ hA.basis hB.basis Complex.I_ne_zero,box_map,box_transpose,box_mul]
    exact ((weil_posDef hA).kronecker (weil_posDef hB)).submatrix finProdFinEquiv.symm.injective

end
end ZilberPink.Coordinates.HodgeProduct
