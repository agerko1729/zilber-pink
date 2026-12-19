import ZilberPink.ABWTurn
import ZilberPink.ABWDetection

/-!
# Integral characters in an adapted basis

An integral row in the adapted basis extends to an
integral row on the ambient lattice. Its height is
at most its maximum coefficient times the frame size.
-/

namespace ZilberPink.DyadicOrbit

open Module
noncomputable section

local notation "R" => ℤ_[2]

namespace ShortRows

variable {q n : ℕ}

def maxHeight (f : ZVec q) : ℕ := Finset.univ.sup fun j => (f j).natAbs

namespace Frame

variable (F : Frame q) (f : ZVec q)

def ambient : ZVec q := ∑ j, f j • F.cov j

private theorem sum_bound (w : Fin q → ZVec q) (s : Finset (Fin q)) :
    height (∑ j ∈ s, w j) ≤ ∑ j ∈ s, height (w j) := by
  induction s using Finset.induction_on with
  | empty => simp [height]
  | insert j s h ih =>
    rw [Finset.sum_insert h,Finset.sum_insert h]
    exact (height_add _ _).trans (Nat.add_le_add_left ih _)

theorem ambient_bound : height (F.ambient f) ≤ maxHeight f * F.weight := by
  refine (sum_bound _ Finset.univ).trans ?_
  refine le_trans ?_ (Nat.mul_le_mul_left _ (show size F.cov ≤ F.weight from Nat.le_add_left _ _))
  rw [size,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [height_smul]
  exact Nat.mul_le_mul_right _ (Finset.le_sup (f := fun j => (f j).natAbs) (Finset.mem_univ i))

theorem ambient_pair (j : Fin q) : dotProduct (F.ambient f) (F.vec j) = f j := by
  rw [ambient,sum_dotProduct]
  simp only [smul_dotProduct,pairing,smul_eq_mul,mul_ite,mul_one,mul_zero]
  simp

theorem ambient_eval (x : Space q) :
    test (F.ambient f) x = ∑ j, (f j:R) * F.eval j x := by
  conv_lhs => rw [← F.expand x]
  simp only [map_sum,map_smul,test_column,ambient_pair,smul_eq_mul,mul_comm]

def Character (J : Finset (Fin q)) (D : Submodule R (Space q)) (m : ℕ) : Prop :=
  (∃ j ∈ J, f j ≠ 0) ∧ ∀ x ∈ D, test (F.ambient f) x ∈ multiples R m

variable {f}

theorem not_zero_on_columns {B : Fin n → ZVec q} {J : Finset (Fin q)}
    (h : F.space J = saturation (columns B)) (hf : ∃ j ∈ J, f j ≠ 0) :
    ∃ i, dotProduct (F.ambient f) (B i) ≠ 0 := by
  by_contra! hz
  let L := test (F.ambient f)
  have he : columns B ≤ L.ker := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    change test (F.ambient f) (column (B i)) = 0
    rw [test_column,hz,Int.cast_zero]
  obtain ⟨j,hj,hn⟩ := hf
  have ha := saturation_le _ he (saturation_ker L) (h ▸ F.vec_mem hj)
  change test (F.ambient f) (column (F.vec j)) = 0 at ha
  rw [test_column,ambient_pair,Int.cast_eq_zero] at ha
  exact hn ha

end Frame

end ShortRows

end
end ZilberPink.DyadicOrbit
