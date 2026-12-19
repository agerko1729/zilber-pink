import ZilberPink.YAReduction

/-!
# Preserving two extra digits through the change of basis
-/

namespace ZilberPink.Trace
open Matrix
noncomputable section

variable {D : Type*} [Fintype D] [DecidableEq D] {C E : (Matrix D D ℤ_[2])ˣ} {n : ℕ}

theorem red_units_inv {k : ℕ}
    (h : (red k).mapMatrix (C : Matrix D D ℤ_[2]) = (red k).mapMatrix (E : Matrix D D ℤ_[2])) :
    (red k).mapMatrix (↑C⁻¹ : Matrix D D ℤ_[2]) = (red k).mapMatrix (↑E⁻¹ : Matrix D D ℤ_[2]) := by
  let f := Units.map ((red k).mapMatrix (m := D)).toMonoidHom
  have he : f C = f E := Units.ext h
  exact congrArg (fun U : (Matrix D D (ZMod (2^k)))ˣ => (↑U⁻¹ : Matrix D D (ZMod (2^k)))) he

theorem red_unit_inv_eq_one {k : ℕ} (h : (red k).mapMatrix (C : Matrix D D ℤ_[2]) = 1) :
    (red k).mapMatrix (↑C⁻¹ : Matrix D D ℤ_[2]) = 1 := by
  rw [← one_mul ((red k).mapMatrix (↑C⁻¹ : Matrix D D ℤ_[2])), ← h, ← map_mul, Units.mul_inv, map_one]
  exact h.symm

theorem conjugated_difference {A B A' B' : Matrix D D ℤ_[2]}
    (hc : (red 2).mapMatrix (C : Matrix D D ℤ_[2]) = 1)
    (he : (red (n+2)).mapMatrix (E : Matrix D D ℤ_[2]) = (red (n+2)).mapMatrix (C : Matrix D D ℤ_[2]))
    (h : (red n).mapMatrix A = (red n).mapMatrix B)
    (hs : (red (n+2)).mapMatrix (B'-A') = (red (n+2)).mapMatrix (B-A)) :
    (red (n+2)).mapMatrix
        ((↑E⁻¹ : Matrix D D ℤ_[2]) * B' * (E : Matrix D D ℤ_[2]) -
         (↑C⁻¹ : Matrix D D ℤ_[2]) * A' * (C : Matrix D D ℤ_[2])) =
      (red (n+2)).mapMatrix (B-A) := by
  have he' : (red (n+2)).mapMatrix ((↑E⁻¹ : Matrix D D ℤ_[2]) * B' * (E : Matrix D D ℤ_[2])) =
      (red (n+2)).mapMatrix ((↑C⁻¹ : Matrix D D ℤ_[2]) * B' * (C : Matrix D D ℤ_[2])) := by
    simp only [map_mul, he, red_units_inv he]
  rw [map_sub, he', ← map_sub, ← sub_mul, ← mul_sub, map_mul, map_mul, hs, ← map_mul, ← map_mul]
  obtain ⟨K,hK⟩ := exists_divided_matrix h
  rw [← hK, mul_smul_comm, smul_mul_assoc]
  apply scaled_matrix_red
  rw [map_mul, map_mul, hc, red_unit_inv_eq_one hc, one_mul, mul_one]

theorem row_difference {x y : D → ℤ_[2]}
    (hc : (red 2).mapMatrix (C : Matrix D D ℤ_[2]) = 1)
    (he : (red (n+2)).mapMatrix (E : Matrix D D ℤ_[2]) = (red (n+2)).mapMatrix (C : Matrix D D ℤ_[2]))
    (h : ∀ j, red n (x j) = red n (y j)) (j : D) :
    red (n+2) ((y ᵥ* (E : Matrix D D ℤ_[2])) j - (x ᵥ* (C : Matrix D D ℤ_[2])) j) =
      red (n+2) (y j-x j) := by
  have he' : red (n+2) ((y ᵥ* (E : Matrix D D ℤ_[2])) j) =
      red (n+2) ((y ᵥ* (C : Matrix D D ℤ_[2])) j) := by
    rw [RingHom.map_vecMul, RingHom.map_vecMul, ← RingHom.mapMatrix_apply,
      ← RingHom.mapMatrix_apply, he]
  have hd (i : D) : (2 : ℤ_[2])^n ∣ y i - x i := by
    rw [← red_zero_iff, map_sub, h, sub_self]
  choose a ha using hd
  have hk : y - x = (2 : ℤ_[2])^n • a := funext ha
  rw [map_sub, he', ← map_sub]
  change red (n+2) ((y ᵥ* (C : Matrix D D ℤ_[2]) - x ᵥ* (C : Matrix D D ℤ_[2])) j) =
    red (n+2) ((y-x) j)
  rw [← sub_vecMul, hk, smul_vecMul]
  apply scaled_red
  rw [RingHom.map_vecMul, ← RingHom.mapMatrix_apply, hc, vecMul_one]
  rfl

end
end ZilberPink.Trace
