import ZilberPink.DiskMeasureDivisor
import ZilberPink.DiskMeasureWeights

/-!
# The total weight of the divisor of an integral polynomial
-/

namespace ZilberPink.Precision.DiskMoments

open Coordinates DiskObstruction
noncomputable section

namespace FunctionField

variable {n : ℕ}

open MeasureTheory MeasureConstruction
variable (P : Distribution n)

def finitePrice : (ZPoly n →₀ ℤ) →+ ℝ where
  toFun d := d.sum (fun p i => (i:ℝ)*P.weight p)
  map_add' a b := by
    classical
    rw [Finsupp.sum_add_index] <;> simp [add_mul]
  map_zero' := by simp

def price : Divisor n →+ ℝ where
  toFun d := (d.1:ℝ)*P.infinity + finitePrice P d.2
  map_add' _ _ := by simp; ring
  map_zero' := by simp

private theorem unit_price {p : ZPoly n} (hp : IsUnit p) : P.weight p = 0 := by
  obtain ⟨u,rfl⟩ := hp
  have h := P.weight_mul u.ne_zero (u⁻¹).ne_zero
  rw [Units.mul_inv] at h
  have h₁ : P.weight 1 = 0 := by simpa using P.weight_C 1
  linarith [P.weight_nonneg u.ne_zero,P.weight_nonneg (u⁻¹).ne_zero]

private theorem associated_price {p q : ZPoly n} (hp : p ≠ 0) (h : Associated p q) :
    P.weight p = P.weight q := by
  obtain ⟨u,rfl⟩ := h
  rw [P.weight_mul hp u.ne_zero,unit_price P u.isUnit,add_zero]

theorem factor_price {p : ZPoly n} (hp : p ≠ 0) : finitePrice P (divisor p).2 = P.weight p := by
  induction p using WfDvdMonoid.induction_on_irreducible with
  | zero => contradiction
  | unit p h => simp [divisor_unit h,unit_price P h]
  | mul p r h hr ih =>
    obtain ⟨q,he,hq⟩ := divisor_irreducible hr
    rw [divisor_mul hr.ne_zero h,Prod.snd_add,map_add,ih h,P.weight_mul hr.ne_zero h,associated_price P hr.ne_zero he,hq]
    simp [finitePrice]

theorem price_divisor {p : ZPoly n} (hp : p ≠ 0) :
    price P (divisor p) = ∫ z, logNorm p z ∂P.μ := by
  change ((-(p.totalDegree:ℤ):ℤ):ℝ)*P.infinity + finitePrice P (divisor p).2 = _
  rw [factor_price P hp,Distribution.weight]
  push_cast
  ring

end FunctionField
end
end ZilberPink.Precision.DiskMoments
