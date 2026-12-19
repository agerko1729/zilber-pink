import ZilberPink.ABNGram

/-!
# Diagonal bounds and quadratic forms

The norm without a subscript on a coordinate vector is
the supremum norm. The length uses the Hermitian form.
-/

namespace ZilberPink.Coordinates.Tensor

open scoped ComplexOrder
noncomputable section

variable {ι : Type} [Fintype ι] {A : Matrix ι ι ℂ} {U : ℝ}

def gramLength (A : Matrix ι ι ℂ) (v : ι → ℂ) : ℝ :=
  Real.sqrt (MetricCompact.quadratic A v)

theorem gramLength_sq (hA : A.PosSemidef) (v : ι → ℂ) :
    gramLength A v ^ 2 = MetricCompact.quadratic A v :=
  Real.sq_sqrt (Complex.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg v)).1

theorem mulVec_le_length (hA : A.PosSemidef) (hU : 1 ≤ U) (h : ∀ i, (A i i).re ≤ U) (v : ι → ℂ) :
    ‖A.mulVec v‖ ≤ U * gramLength A v := by
  have hv : 0 ≤ gramLength A v := Real.sqrt_nonneg _
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow]
  have hz := coordinate_gram hA v i
  change ‖A.mulVec v i‖^2 ≤ _ * MetricCompact.quadratic A v at hz
  rw [← gramLength_sq hA v] at hz
  exact hz.trans (mul_le_mul_of_nonneg_right ((h i).trans (by nlinarith only [hU])) (sq_nonneg _))

theorem norm_dot_le (v w : ι → ℂ) :
    ‖dotProduct v w‖ ≤ Fintype.card ι * ‖v‖ * ‖w‖ := by
  calc
    _ ≤ ∑ i, ‖v i * w i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : ι, ‖v‖ * ‖w‖ := Finset.sum_le_sum fun i _ => by
      rw [norm_mul]
      exact mul_le_mul (norm_le_pi_norm _ _) (norm_le_pi_norm _ _) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp [mul_assoc]

theorem gramLength_le (hA : A.PosSemidef) (hU : 1 ≤ U) (h : ∀ i, (A i i).re ≤ U) (v : ι → ℂ) :
    gramLength A v ≤ Fintype.card ι * U * ‖v‖ := by
  by_cases hp : 0 < gramLength A v
  · apply le_of_mul_le_mul_right _ hp
    rw [← pow_two,gramLength_sq hA]
    have he := norm_dot_le (star v) (A.mulVec v)
    rw [norm_star] at he
    calc
      _ ≤ _ := (Complex.re_le_norm _).trans he
      _ ≤ Fintype.card ι * ‖v‖ * (U * gramLength A v) :=
        mul_le_mul_of_nonneg_left (mulVec_le_length hA hU h v) (by positivity)
      _ = _ := by ring
  exact (le_of_not_gt hp).trans (by positivity)

end
end ZilberPink.Coordinates.Tensor
