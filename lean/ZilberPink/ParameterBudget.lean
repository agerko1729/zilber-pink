import ZilberPink.ParameterDeleted
import ZilberPink.CharacterArithmeticCurve

/-!
# A polynomial precision budget for the component of the simultaneous root cover
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open Separation Polynomial
namespace Equation

def sizeBound (n k : ℕ) := k+n*branchDegree k
def spanBound (k : ℕ) := branchCost k + pairCost (branchCost k) (branchCost k)
def motionBound (n k : ℕ) := 2*((k+k)*k+k*(1+spanBound k+64*(sizeBound n k+2)^2))
def budget (q r n k : ℕ) := 1+q+r+sizeBound n k+k^n+spanBound k+4*k+motionBound n k

variable {k q r n d a : ℕ}

private theorem log_two_bound : Real.log 2 ≤ 1 := by
  linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

theorem span_bound (k : ℕ) : parameterHeight (branchCost k) (branchCost k) ≤ spanBound k := by
  unfold parameterHeight
  refine (mul_le_of_le_one_right (by positivity) log_two_bound).trans ?_
  exact_mod_cast (show max (branchCost k) (pairCost (branchCost k) (branchCost k)) ≤ spanBound k by
    unfold spanBound
    omega)

theorem motion_bound (ha : a ≤ sizeBound n k) :
    heightCost a k (parameterHeight (branchCost k) (branchCost k)) (fieldHeight k) ≤ motionBound n k := by
  have hb : fieldHeight k ≤ ((k+k)*k:ℕ) :=
    mul_le_of_le_one_right (by positivity) log_two_bound
  have ht := span_bound k
  unfold heightCost radiusCost motionBound
  push_cast at hb ⊢
  gcongr

theorem sufficient {E : ℝ} (ha : a ≤ sizeBound n k) (hd : d ≤ k^n) (he : E ≤ k) (hi : E⁻¹ ≤ k) :
    let t := parameterHeight (branchCost k) (branchCost k)
    heightCost a k t (fieldHeight k) + q ≤ budget q r n k ∧
      Characters.Bounds r q a d t E (budget q r n k) := by
  have hb := motion_bound ha
  have ht := span_bound k
  have hr : (a:ℝ) ≤ sizeBound n k := by exact_mod_cast ha
  have hv : (d:ℝ) ≤ (k^n:ℕ) := by exact_mod_cast hd
  simp only [budget,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  constructor
  · linarith only [hb,Nat.cast_nonneg (α := ℝ) r,Nat.cast_nonneg (α := ℝ) (sizeBound n k),
      Nat.cast_nonneg (α := ℝ) (k^n),Nat.cast_nonneg (α := ℝ) (spanBound k),Nat.cast_nonneg (α := ℝ) k]
  constructor <;> linarith only [he,hi,ht,hr,hv,Nat.cast_nonneg (α := ℝ) q,Nat.cast_nonneg (α := ℝ) r,
    Nat.cast_nonneg (α := ℝ) (sizeBound n k),Nat.cast_nonneg (α := ℝ) (k^n),
    Nat.cast_nonneg (α := ℝ) (spanBound k),Nat.cast_nonneg (α := ℝ) k,Nat.cast_nonneg (α := ℝ) (motionBound n k)]

end Equation
end
end ZilberPink.Energy.Characters
