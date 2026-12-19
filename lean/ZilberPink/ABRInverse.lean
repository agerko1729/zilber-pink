import ZilberPink.ABRBounds

/-!
# Two-sided comparison of Hermitian lengths

The auxiliary operator inverts the polarization. Its
product with the positive form squares to a coordinate
isometry. A diagonal bound is then sufficient.
-/

namespace ZilberPink.Coordinates.Tensor

open scoped ComplexOrder
noncomputable section

variable {ι : Type} [Fintype ι] (A P : Matrix ι ι ℂ) {T U : ℝ}

theorem length_comparison (hA : A.PosSemidef) (hU : 1 ≤ U) (hd : ∀ i, (A i i).re ≤ U)
    (hT : U ≤ T) (hn : Fintype.card ι * U ≤ T) (hp : ∀ v, ‖P.mulVec v‖ ≤ T * ‖v‖)
    (hi : ∀ v, ‖(P*A).mulVec ((P*A).mulVec v)‖ = ‖v‖) (v : ι → ℂ) :
    gramLength A v ≤ T^5 * ‖v‖ ∧ ‖v‖ ≤ T^5 * gramLength A v := by
  have h₁ := hU.trans hT
  have h₀ : 0 ≤ T := zero_le_one.trans h₁
  have h (x : ι → ℂ) : gramLength A x ≤ T * ‖x‖ :=
    (gramLength_le hA hU hd x).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
  have g (x : ι → ℂ) : ‖(P*A).mulVec x‖ ≤ T^2 * gramLength A x := by
    rw [← Matrix.mulVec_mulVec,pow_two,mul_assoc]
    refine (hp _).trans (mul_le_mul_of_nonneg_left ?_ h₀)
    exact (mulVec_le_length hA hU hd x).trans (mul_le_mul_of_nonneg_right hT (Real.sqrt_nonneg _))
  constructor
  · exact (h v).trans (mul_le_mul_of_nonneg_right (by simpa using
      (pow_le_pow_right₀ h₁ (by decide : 1 ≤ 5))) (norm_nonneg _))
  calc
    ‖v‖ = ‖(P*A).mulVec ((P*A).mulVec v)‖ := (hi v).symm
    _ ≤ T^2 * gramLength A ((P*A).mulVec v) := g _
    _ ≤ T^2 * (T * (T^2 * gramLength A v)) :=
      mul_le_mul_of_nonneg_left ((h _).trans (mul_le_mul_of_nonneg_left (g _) h₀)) (sq_nonneg _)
    _ = _ := by ring

end
end ZilberPink.Coordinates.Tensor
