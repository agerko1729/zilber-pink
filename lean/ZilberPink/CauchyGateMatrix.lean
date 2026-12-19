import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.NoncommRing

namespace ZilberPink.CauchyGate

noncomputable section

open Matrix
variable {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R]

/-- The doubled operator of ADC §H4d. Neither input has to be invertible. -/
def gate (A B : Matrix I I R) : Matrix (I ⊕ I) (I ⊕ I) R :=
  fromBlocks (A + A - A*B*A) (A*B - 1) (1 - B*A) B

def upper (A : Matrix I I R) : Matrix (I ⊕ I) (I ⊕ I) R := fromBlocks 1 A 0 1

def lower (A : Matrix I I R) : Matrix (I ⊕ I) (I ⊕ I) R := fromBlocks 1 0 A 1

theorem factor (A B : Matrix I I R) :
    gate A B = upper A * lower (-B) * upper A * fromBlocks 0 (-1) 1 0 := by
  simp only [gate,upper,lower,fromBlocks_multiply]
  congr 1 <;> noncomm_ring

theorem turn : (fromBlocks 0 (-1) 1 0 : Matrix (I ⊕ I) (I ⊕ I) R) =
    upper (-1) * lower 1 * upper (-1) := by
  simp [upper,lower,fromBlocks_multiply]

@[simp] theorem det_gate (A B : Matrix I I R) : (gate A B).det = 1 := by
  rw [factor,turn]
  simp only [det_mul,upper,lower,det_fromBlocks_zero₂₁,det_fromBlocks_zero₁₂,det_one,mul_one]

theorem inv_gate (A B : Matrix I I R) :
    (gate A B)⁻¹ = fromBlocks B (1 - B*A) (A*B - 1) (A + A - A*B*A) := by
  apply Matrix.inv_eq_right_inv
  rw [gate,fromBlocks_multiply,← fromBlocks_one]
  congr 1 <;> noncomm_ring

theorem gate_of_inverse {A B : Matrix I I R} (hab : A*B = 1) (hba : B*A = 1) :
    gate A B = fromBlocks A 0 0 B := by simp [gate,hab,hba]

theorem gate_map {S : Type*} [CommRing S] (f : R →+* S) (A B : Matrix I I R) :
    (gate A B).map f = gate (A.map f) (B.map f) := by
  simp [gate,Matrix.fromBlocks_map,Matrix.map_sub,Matrix.map_add,Matrix.map_mul]

end
end ZilberPink.CauchyGate
