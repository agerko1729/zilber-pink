import ZilberPink.ABWKernel
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Integral rows, columns and congruences

The column span is taken over the dyadic integers.
Heights use the sum of absolute values in fixed coordinates.
-/

namespace ZilberPink.DyadicOrbit

open Module
noncomputable section

local notation "R" => ℤ_[2]
namespace ShortRows

abbrev Space (q : ℕ) := Fin q → R
abbrev ZVec (q : ℕ) := Fin q → ℤ

variable {q n : ℕ}

def height (v : ZVec q) : ℕ := ∑ j, (v j).natAbs

def size (B : Fin n → ZVec q) : ℕ := ∑ i, height (B i)

theorem entry_le_height (v : ZVec q) (i) : (v i).natAbs ≤ height v :=
  Finset.single_le_sum (f := fun j => (v j).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

theorem height_le_size (B : Fin n → ZVec q) (i) : height (B i) ≤ size B :=
  Finset.single_le_sum (f := fun j => height (B j)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

theorem height_sub (v w : ZVec q) : height (v-w) ≤ height v + height w := by
  unfold height
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => Int.natAbs_sub_le _ _

theorem height_smul (c : ℤ) (v : ZVec q) : height (c • v) = c.natAbs * height v := by
  simp only [height,Pi.smul_apply,smul_eq_mul,Int.natAbs_mul,Finset.mul_sum]

private theorem abs_sum_le (f : ZVec q) (s : Finset (Fin q)) :
    (∑ i ∈ s, f i).natAbs ≤ ∑ i ∈ s, (f i).natAbs := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

theorem dot_le (f v : ZVec q) : (dotProduct f v).natAbs ≤ height f * height v := by
  refine (abs_sum_le (fun i => f i * v i) Finset.univ).trans ?_
  rw [show height v = ∑ i, (v i).natAbs from rfl,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Int.natAbs_mul]
  exact Nat.mul_le_mul_right _ (entry_le_height f i)

def column (v : ZVec q) : Space q := fun i => (v i : R)

def test (f : ZVec q) : Space q →ₗ[R] R := dotProductBilin R R (column f)

theorem test_column (f v : ZVec q) : test f (column v) = (dotProduct f v : ℤ) := by
  change ∑ i, (f i:R) * (v i:R) = ↑(∑ i, f i * v i)
  simp only [Int.cast_sum,Int.cast_mul]

def columns (B : Fin n → ZVec q) : Submodule R (Space q) := Submodule.span R (Set.range (column ∘ B))

theorem column_mem (B : Fin n → ZVec q) (i) : column (B i) ∈ columns B := Submodule.subset_span ⟨i,rfl⟩

theorem standard_columns : columns (fun i : Fin q => Pi.single i 1) = ⊤ := by
  have he : (column ∘ (fun i : Fin q => Pi.single i 1)) = Pi.basisFun R (Fin q) := by
    ext i j
    simp [column,Pi.single_apply]
  rw [columns,he,(Pi.basisFun R _).span_eq]

theorem digit_loss (c : ℤ) (hc : c ≠ 0) :
    2^(c:R).valuation ≤ c.natAbs ∧ (c:R) ∣ (2:R)^(c:R).valuation := by
  have hn : (c:R) ≠ 0 := Int.cast_ne_zero.mpr hc
  have hh := (digit_dvd _ hn _).mpr dvd_rfl
  have hZ := (PadicInt.pow_p_dvd_int_iff _ _).mp hh
  have hd : 2^(c:R).valuation ∣ c.natAbs := by
    simpa using Int.natAbs_dvd_natAbs.mpr hZ
  exact ⟨Nat.le_of_dvd (Int.natAbs_pos.mpr hc) hd,(digit_dvd _ hn _).mp dvd_rfl⟩

end ShortRows

end
end ZilberPink.DyadicOrbit
