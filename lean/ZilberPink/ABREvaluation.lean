import ZilberPink.ABRGauge

/-!
# Comparing monomial lengths and evaluation in the same gauge

Each monomial lifts to one unit coordinate. Evaluation at
one takes a trace with at most $(r+1)^d$ terms on a minimal
lift. These estimates work on every locus containing one.
-/

namespace ZilberPink.Coordinates.Jets

open Module Tensor
noncomputable section

variable {r d : ℕ} {G : Set (Mat r)} {w : ℤ} {a : Fin r → ℤ}
    {Q : Matrix (Fin r) (Fin r) ℚ} {B : Mat r}

private theorem norm_trace_le (v : Tensor.Inputs r d) : ‖diagonalSum r d v‖ ≤ (r+1:ℝ)^d * ‖v‖ := by
  simp only [diagonalSum,LinearMap.sum_apply,LinearMap.proj_apply]
  calc
    _ ≤ ∑ i : Slot r d, ‖v (fun _ => (i,i))‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Slot r d, ‖v‖ := Finset.sum_le_sum fun _ _ => norm_le_pi_norm _ _
    _ = _ := by simp

theorem QuotientGauge.bounds {e : PolynomialGauge G d} (he : QuotientGauge w a Q B e)
    (hG : 1 ∈ G) {T : ℝ} (hT : 0 ≤ T)
    (h : ∀ v : Tensor.Inputs r d, weilLength w a Q B v ≤ T * ‖v‖ ∧ ‖v‖ ≤ T * weilLength w a Q B v) :
    (∀ i, ‖e (monomialOn G d i)‖ ≤ T) ∧
    (∀ p : groupPolynomials G d, ‖p.val ⟨1,hG⟩‖ ≤ ((r+1:ℝ)^d * T) * ‖e p‖) := by
  constructor
  · intro i
    obtain ⟨s,hs⟩ := polynomialMap_monomial G d i
    rw [← hs]
    have hn : ‖(Pi.single s 1 : Tensor.Inputs r d)‖ ≤ 1 := by
      apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
      intro t
      rw [Pi.single_apply]
      split_ifs <;> simp
    exact ((he.1 _).trans (h _).1).trans ((mul_le_mul_of_nonneg_left hn hT).trans_eq (mul_one _))
  intro p
  obtain ⟨v,hv,hl⟩ := he.2 p
  have hp : p.val ⟨1,hG⟩ = diagonalSum r d v := by
    rw [← hv]
    change matrixFunction G d v ⟨1,hG⟩ = _
    rw [matrixFunction_apply,rho_one,Matrix.one_mulVec]
  rw [hp,hl,mul_assoc]
  exact (norm_trace_le v).trans (mul_le_mul_of_nonneg_left (h _).2 (by positivity))

end
end ZilberPink.Coordinates.Jets
