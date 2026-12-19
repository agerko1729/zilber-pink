import ZilberPink.CMHeightField
import ZilberPink.CMHeightChartCost

/-!
# Bounding primitive discriminants by the chart cost of a point

The Legendre parameter may be any coordinate in any valid chart
of the arithmetic point.
-/

namespace ZilberPink.Legendre

open Coordinates Precision
noncomputable section

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem parameterCost_le {b : ℕ} {x : K} (hd : Module.finrank ℚ K ≤ b) (hh : HeightLE x b) :
    parameterCost x ≤ 2*(b:ℝ)^2 := by
  have hb : (1:ℝ) ≤ b := Nat.one_le_cast.mpr ((Module.finrank_pos (R:=ℚ) (M:=K)).trans_le hd)
  have he : (Module.finrank ℚ K:ℝ) ≤ b := Nat.cast_le.mpr hd
  have hl : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have ht : Height.logHeight₁ x ≤ (b:ℝ)*(b:ℝ) := by
    refine (hh.trans (mul_le_of_le_one_right (by positivity) hl)).trans ?_
    exact mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)
  unfold parameterCost
  nlinarith only [ht,he,hb]

theorem discriminant_arithmeticCost :
    ∃ C : ℝ, 0 < C ∧ ∀ {n b m : ℕ} {z : Vec n} {i : Fin n},
      Locus.ArithmeticCost z b b → z i ∈ parameterPoints m → (m:ℝ) ≤ C * (b:ℝ)^4 := by
  obtain ⟨C,hC,h⟩ := discriminant_parameterCost
  refine ⟨4*C,by positivity,?_⟩
  rintro n b m z i ⟨J,hJ,_,hm,hd,hh⟩ hz
  letI := hJ
  let y := fun i => (⟨z i,hm i⟩ : J)
  have hy := parameterCost_le hd (hh J le_rfl y rfl i)
  calc
    _ ≤ C * (parameterCost (y i))^2 := h J (algebraMap J ℂ) (y i) hz
    _ ≤ C * (2*(b:ℝ)^2)^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (zero_le_one.trans (one_le_parameterCost _)) hy 2) hC.le
    _ = _ := by ring

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {M : ProjectiveModel X n}

theorem discriminant_chartCost (hM : M.StableOverAlgebraics) :
    ∃ (C : ℝ) (a : ℕ), 0 < C ∧ ∀ {x : X}, Chow.DefinedOverAlgebraics M.chow {x} →
      ∀ {j i m}, M.rep x j ≠ 0 → M.chart j x i ∈ parameterPoints m →
        (m:ℝ) ≤ C*(2+(M.chartCost (M.pointsOf (fun _ => x) 0) : ℝ))^a := by
  obtain ⟨C,hC,h⟩ := discriminant_arithmeticCost
  obtain ⟨N,hN⟩ := hM.point_cost_of_chartCost
  refine ⟨C,N*4,hC,fun {x} hx {j i m} hj hi => ?_⟩
  simpa only [Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat,pow_mul] using h (hN x hx j hj) hi

end
end ZilberPink.Legendre
