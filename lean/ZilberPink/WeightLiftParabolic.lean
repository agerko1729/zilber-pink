import ZilberPink.HodgeProductMatrix
import ZilberPink.MTFiltration

/-!
# Filtration of the differential on a tensor product

A strict lowering entry in either factor appears on an
off-diagonal entry of the product. To detect the first
factor it suffices for the second factor to be nonzero.
-/

namespace ZilberPink.Coordinates.HodgeProduct

noncomputable section
open Segre
variable {r s : ℕ}

variable (a : Fin r → ℤ) (b : Fin s → ℤ)

theorem box_upper (hs : 0 < s) (X : Mat r) (Y : Mat s)
    (hY : ∀ i j, b i < b j → Y i j = 0) :
    (∀ u v, label a b u < label a b v → (box X 1 + box 1 Y : Mat (r*s)) u v = 0) ↔
      ∀ i j, a i < a j → X i j = 0 := by
  constructor
  · intro h i j hij
    let k : Fin s := ⟨0,hs⟩
    have hn : i ≠ j := fun e => by rw [e] at hij; exact hij.false
    simpa [Matrix.one_apply,hn] using h (index i k) (index j k) (by simp [hij])
  · intro hX u v h
    obtain ⟨i,j,rfl⟩ := exists_index u
    obtain ⟨k,l,rfl⟩ := exists_index v
    simp only [label_index] at h
    simp only [Matrix.add_apply,box_index,Matrix.one_apply]
    have h₁ : X i k * (if j = l then 1 else 0) = 0 := by
      by_cases hj : j = l
      · subst l
        rw [hX i k (by omega),zero_mul]
      · rw [if_neg hj,mul_zero]
    have h₂ : (if i = k then 1 else 0) * Y j l = 0 := by
      by_cases hi : i = k
      · subst k
        rw [hY j l (by omega),mul_zero]
      · rw [if_neg hi,zero_mul]
    rw [h₁,h₂,zero_add]

theorem box_in_frame {A : Mat r} {B : Mat s} (hA : A.det ≠ 0) (hB : B.det ≠ 0)
    (X : Mat r) (Y : Mat s) :
    sandwich (box A B)⁻¹ (box A B) (box X 1 + box 1 Y) =
      box (sandwich A⁻¹ A X) 1 + box 1 (sandwich B⁻¹ B Y) := by
  change (box A B)⁻¹ * (box X 1 + box 1 Y) * box A B = box (A⁻¹*X*A) 1 + box 1 (B⁻¹*Y*B)
  simp only [box_inv hA hB,mul_add,add_mul,box_mul,mul_one,
    A.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hA),B.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hB)]

theorem box_mem_parabolic_iff {A : Mat r} {B : Mat s} (hs : 0 < s) (hA : A.det ≠ 0) (hB : B.det ≠ 0)
    (X : Mat r) (Y : Mat s) (hY : Y ∈ parabolic b B) :
    box X 1 + box 1 Y ∈ parabolic (label a b) (box A B) ↔ X ∈ parabolic a A := by
  rw [← endFiltration_zero,mem_endFiltration_iff (box_det_ne hA hB),box_in_frame hA hB,
    ← endFiltration_zero,mem_endFiltration_iff hA]
  rw [← endFiltration_zero,mem_endFiltration_iff hB] at hY
  simp only [add_zero] at hY ⊢
  exact box_upper a b hs _ _ hY

end
end ZilberPink.Coordinates.HodgeProduct
