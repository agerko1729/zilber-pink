import ZilberPink.DiskMeasureFractions

/-!
# Nonarchimedean absolute values on the rational function field
-/

namespace ZilberPink.Precision.DiskMoments

open Coordinates DiskObstruction
noncomputable section

namespace FunctionField

variable {n : ℕ}

variable (v : Option (ZPoly n))

def value (x : K n) : ℝ := if x = 0 then 0 else Real.exp (-(place v (orders x):ℝ))

theorem nonneg (x : K n) : 0 ≤ value v x := by unfold value; split_ifs <;> positivity

theorem nonarch (x y : K n) : value v (x+y) ≤ max (value v x) (value v y) := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  by_cases hz : x+y = 0
  · rw [value,if_pos hz]
    exact (nonneg v x).trans (le_max_left _ _)
  have h := min_le_orders_add hx hy hz v
  unfold value
  rw [if_neg hx,if_neg hy,if_neg hz]
  rcases min_le_iff.mp h with h|h
  · exact le_max_of_le_left (Real.exp_le_exp.mpr (neg_le_neg (Int.cast_le.mpr h)))
  exact le_max_of_le_right (Real.exp_le_exp.mpr (neg_le_neg (Int.cast_le.mpr h)))

def atPlace : AbsoluteValue (K n) ℝ where
  toFun := value v
  map_mul' x y := by
    rcases eq_or_ne x 0 with rfl|hx
    · simp [value]
    rcases eq_or_ne y 0 with rfl|hy
    · simp [value]
    simp only [value,if_neg (mul_ne_zero hx hy),if_neg hx,if_neg hy,orders_mul hx hy,map_add,Int.cast_add]
    rw [neg_add,Real.exp_add]
  nonneg' := nonneg v
  eq_zero' x := by simp [value]
  add_le' x y := (nonarch v x y).trans (max_le (le_add_of_nonneg_right (nonneg v y)) (le_add_of_nonneg_left (nonneg v x)))

theorem log_atPlace {x : K n} (hx : x ≠ 0) : Real.log (atPlace v x) = -(place v (orders x):ℝ) := by
  change Real.log (value v x) = _
  rw [value,if_neg hx,Real.log_exp]

theorem finitely_supported {x : K n} (hx : x ≠ 0) {p : ZPoly n} (hp : p ∉ (orders x).2.support) :
    atPlace (some p) x = 1 := by
  change value (some p) x = _
  rw [value,if_neg hx]
  change Real.exp (-((orders x).2 p:ℝ)) = _
  simp [Finsupp.notMem_support_iff.mp hp]

end FunctionField
end
end ZilberPink.Precision.DiskMoments
