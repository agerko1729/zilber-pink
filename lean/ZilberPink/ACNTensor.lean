import ZilberPink.ACNReduction
import ZilberPink.DetectorAction

/-!
# Principal congruence is preserved in tensor coordinates

The augmented matrix, block action and tensor powers
have the same entry formulas over every commutative ring.
-/

namespace ZilberPink.Coordinates

noncomputable section

open PrincipalLevel
variable {r : ℕ}

namespace Tensor

variable {K : Type} [CommRing K] (m k : ℕ)

private def padded (A : Matrix (Fin r) (Fin r) K) : Matrix (Option (Fin r)) (Option (Fin r)) K
  | none, none => 1
  | some i, some j => A i j
  | _, _ => 0

def tensorOver (A : Matrix (Fin r) (Fin r) K) : Matrix (Word r m k) (Word r m k) K :=
  fun i j => ∏ t, if (i t).2 = (j t).2 then ∏ s, padded A ((i t).1 s) ((j t).1 s) else 0

theorem tensorOver_complex (A : Mat r) : tensorOver m k A = rho m k A := by
  have h : padded A = pad A := by ext i j; cases i <;> cases j <;> rfl
  unfold tensorOver
  rw [h]
  rfl

theorem tensorOver_cast (A : Matrix (Fin r) (Fin r) ℤ) :
    cast K (tensorOver m k A) = tensorOver m k (cast K A) := by
  have h (i j : Option (Fin r)) : (padded A i j : K) = padded (cast K A) i j := by
    cases i <;> cases j <;> simp [padded,PrincipalLevel.cast]
  ext i j
  change ((tensorOver m k A i j : ℤ) : K) = tensorOver m k (cast K A) i j
  unfold tensorOver
  rw [Int.cast_prod]
  refine Finset.prod_congr rfl fun t _ => ?_
  split_ifs
  · rw [Int.cast_prod]
    exact Finset.prod_congr rfl fun _ _ => h _ _
  · exact Int.cast_zero

theorem tensorOver_one : tensorOver m k (1 : Matrix (Fin r) (Fin r) ℤ) = 1 := by
  have h : cast ℂ (tensorOver m k (1 : Matrix (Fin r) (Fin r) ℤ)) = cast ℂ 1 := by
    rw [tensorOver_cast,map_one,tensorOver_complex,rho_one]
    exact (RingHom.map_one _).symm
  exact Matrix.ext fun i j => Int.cast_injective (congrFun (congrFun h i) j)

theorem tensorOver_level {n : ℕ} {A : Matrix (Fin r) (Fin r) ℤ} (h : AtLevel n A) :
    AtLevel n (tensorOver m k A) := by
  have he : cast (ZMod n) A = cast (ZMod n) 1 := h.trans (map_one _).symm
  rw [AtLevel,tensorOver_cast,he,← tensorOver_cast,tensorOver_one]
  exact RingHom.map_one _

theorem rho_pow (A : Mat r) (n : ℕ) : rho m k (A^n) = (rho m k A)^n :=
  map_pow ({ toFun := rho m k, map_mul' := rho_mul m k, map_one' := rho_one m k } :
    Mat r →* Matrix (Word r m k) (Word r m k) ℂ) A n

end Tensor

end

end ZilberPink.Coordinates
