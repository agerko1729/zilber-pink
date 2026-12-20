import ZilberPink.HiggsGermZero
import ZilberPink.ABNGram
import ZilberPink.ABMMetric

/-!
# Graded energy from diagonal estimates in a flat marking
-/

namespace ZilberPink.Coordinates.HiggsGerm

open Matrix FixedPart
open scoped ComplexOrder
noncomputable section

variable {r : ℕ} {w p : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {B : Mat r} {v : Vec r} {C D : ℝ}

theorem mass_le_weil (hB : Polarized w a Q B) :
    mass w a Q B v p ≤ MetricCompact.quadratic (weilForm w a Q B) v := by
  rw [MetricCompact.quadratic,weilForm,weil_metric_formula hB,Complex.re_sum]
  change mass w a Q B v p ≤ ∑ q ∈ Finset.univ.image a, mass w a Q B v q
  by_cases hh : mass w a Q B v p = 0
  · rw [hh]; exact Finset.sum_nonneg (fun i _ => mass_nonneg hB v i)
  obtain ⟨i,hi⟩ := label_of_mass hh
  exact Finset.single_le_sum (fun j _ => mass_nonneg hB v j) (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi⟩)

theorem mass_bound (hB : Polarized w a Q B) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hm : ∀ i, (weilForm w a Q B i i).re ≤ C) (hv : ∀ i, ‖v i‖ ≤ D) :
    mass w a Q B v p ≤ (r:ℝ)^2 * C * D^2 := by
  let A := weilForm w a Q B
  have hA : A.PosSemidef := (weil_posDef hB).posSemidef
  have he (i j) : ‖A i j‖ ≤ C := by
    have hh := Tensor.coordinate_gram hA (Pi.single j 1) i
    rw [Pi.star_single,star_one,mulVec_single_one,single_one_dotProduct,col_apply,col_apply] at hh
    apply (sq_le_sq₀ (norm_nonneg _) hC).mp
    exact hh.trans (by rw [pow_two]; exact mul_le_mul (hm i) (hm j) (Complex.nonneg_iff.mp hA.diag_nonneg).1 hC)
  have ht (i) : ‖A.mulVec v i‖ ≤ r * (C * D) := calc
    _ ≤ ∑ j, ‖A i j * v j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin r, C * D := Finset.sum_le_sum fun j _ => by
      rw [norm_mul]; exact mul_le_mul (he _ _) (hv _) (norm_nonneg _) hC
    _ = _ := by simp
  calc
    _ ≤ (dotProduct (star v) (A.mulVec v)).re := mass_le_weil hB
    _ ≤ ‖dotProduct (star v) (A.mulVec v)‖ := Complex.re_le_norm _
    _ ≤ ∑ i, ‖star (v i) * A.mulVec v i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin r, D * (r * (C * D)) := Finset.sum_le_sum fun i _ => by
      rw [norm_mul,norm_star]; exact mul_le_mul (hv _) (ht _) (norm_nonneg _) hD
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring

end
end ZilberPink.Coordinates.HiggsGerm
