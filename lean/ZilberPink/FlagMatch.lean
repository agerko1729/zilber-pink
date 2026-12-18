import Mathlib.Analysis.Analytic.Constructions
import Mathlib.LinearAlgebra.Matrix.Block
import ZilberPink.PeriodZero

namespace ZilberPink.Coordinates

variable {r : ℕ} {B C : Mat r}

/-- Polynomial coordinates testing equality of the two filtrations on invertible frames. -/
noncomputable def flagMatch (a : Fin r → ℤ) (B C : Mat r) : Fin r × Fin r → ℂ :=
  fun ij => if a ij.1 < a ij.2 then (B.adjugate * C) ij.1 ij.2 else 0

private theorem step_subset_of_triangular (a : Fin r → ℤ) (hB : B.det ≠ 0)
    (h : (B⁻¹ * C).BlockTriangular (fun i => OrderDual.toDual (a i))) (p : ℤ) :
    step a C p ⊆ step a B p := by
  rintro _ ⟨v, hv, rfl⟩
  apply (mem_step_iff a B (isUnit_iff_ne_zero.mpr hB) _ _).mpr
  intro i hi
  rw [Matrix.mulVec_mulVec]
  change ∑ j, (B⁻¹ * C) i j * v j = 0
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : p ≤ a j
  · have hij : (B⁻¹ * C) i j = 0 := h ((lt_of_not_ge hi).trans_le hj)
    rw [hij, zero_mul]
  · rw [hv j hj, mul_zero]

theorem flagMatch_eq_zero (a : Fin r → ℤ) (hB : B.det ≠ 0) (hC : C.det ≠ 0) :
    flagMatch a B C = 0 ↔ ∀ p, step a B p = step a C p := by
  have hu := isUnit_iff_ne_zero.mpr hB
  have he (i j) : (B⁻¹ * C) i j = 0 ↔ (B.adjugate * C) i j = 0 := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
      mul_eq_zero]
    exact or_iff_right (inv_ne_zero hB)
  constructor
  · intro hm
    let b := fun i => OrderDual.toDual (a i)
    have ht : (B⁻¹ * C).BlockTriangular b := by
      intro i j hij
      change a i < a j at hij
      apply (he i j).mpr
      simpa only [flagMatch, if_pos hij, Pi.zero_apply] using congrFun hm (i, j)
    have hd : IsUnit (B⁻¹ * C).det := by
      rw [Matrix.det_mul]
      exact (B.isUnit_nonsing_inv_det hu).mul (isUnit_iff_ne_zero.mpr hC)
    letI := (B⁻¹ * C).invertibleOfIsUnitDet hd
    have ht' := Matrix.blockTriangular_inv_of_blockTriangular ht
    rw [Matrix.mul_inv_rev, B.nonsing_inv_nonsing_inv hu] at ht'
    exact fun p => Set.Subset.antisymm (step_subset_of_triangular a hC ht' p)
      (step_subset_of_triangular a hB ht p)
  · intro hf
    funext ⟨i, j⟩
    change (if a i < a j then (B.adjugate * C) i j else 0) = 0
    by_cases hij : a i < a j
    · rw [if_pos hij, ← he]
      exact (mem_step_iff a B hu _ _).mp ((hf _).symm.subset (column_mem_step a C j)) i hij.not_ge
    · exact if_neg hij

theorem analyticAt_flagMatch (a : Fin r → ℤ) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {u : E} {B C : E → Mat r} (hB : ∀ i j, AnalyticAt ℂ (fun t => B t i j) u)
    (hC : ∀ i j, AnalyticAt ℂ (fun t => C t i j) u) :
    AnalyticAt ℂ (fun t => flagMatch a (B t) (C t)) u := by
  have ha (i j) : AnalyticAt ℂ (fun t => (B t).adjugate i j) u := by
    simp_rw [Matrix.adjugate_apply, Matrix.det_apply']
    apply Finset.analyticAt_fun_sum
    intro σ _
    apply AnalyticAt.mul analyticAt_const
    apply Finset.analyticAt_fun_prod
    intro l _
    simp_rw [Matrix.updateRow_apply]
    by_cases h : σ l = j
    · simp only [if_pos h]; exact analyticAt_const
    · simp only [if_neg h]; exact hB _ _
  apply analyticAt_pi_iff.mpr
  rintro ⟨i, j⟩
  by_cases h : a i < a j
  · simp only [flagMatch, if_pos h, Matrix.mul_apply]
    exact Finset.analyticAt_fun_sum _ fun l _ => (ha i l).fun_mul (hC l j)
  · simp only [flagMatch, if_neg h]
    exact analyticAt_const

end ZilberPink.Coordinates
