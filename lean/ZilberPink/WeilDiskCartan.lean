import ZilberPink.DirichletExhaustOrder

/-!
# Bounding Cartan speed by relative quadratic forms

For a Hermitian tangent bounded between minus and plus a multiple
of the metric, the squared Cartan norm is at most the rank times
the square of that multiple.
-/

namespace ZilberPink.Energy.Hermitian

open Matrix Dirichlet
open scoped ComplexOrder

variable {r : ℕ} {A H : Mat r}

private theorem nonneg_of_forms (ha : A.IsHermitian) (h : ∀ v, 0 ≤ qForm v A) : A.PosSemidef := by
  apply PosSemidef.of_dotProduct_mulVec_nonneg ha
  intro v
  have he : star (star v ⬝ᵥ A.mulVec v) = star v ⬝ᵥ A.mulVec v := by
    rw [← star_dotProduct, star_mulVec, ha.eq, ← dotProduct_mulVec]
  exact Complex.nonneg_iff.mpr ⟨h v, (Complex.conj_eq_iff_im.mp he).symm⟩

theorem cartanSq_le_of_qForm (hh : H.PosDef) (ha : A.IsHermitian) {L : ℝ}
    (h : ∀ v, |qForm v A| ≤ L * qForm v H) : cartanSq H A ≤ r * L^2 := by
  have hL : (L • H).IsHermitian := hh.isHermitian.smul (by rfl)
  have h₁ : (L • H + A).PosSemidef := nonneg_of_forms (hL.add ha) fun v => by
    rw [map_add,map_smul,smul_eq_mul]
    linarith only [(abs_le.mp (h v)).1]
  have h₂ : (L • H - A).PosSemidef := nonneg_of_forms (hL.sub ha) fun v => by
    rw [map_sub,map_smul,smul_eq_mul]
    linarith only [(abs_le.mp (h v)).2]
  have he := trace_both_nonneg (h₁.mul_mul_conjTranspose_same H⁻¹) h₂
  have ht : H⁻¹ * (L • H + A) * H⁻¹ * (L • H - A) = L^2 • (1 : Mat r) - (H⁻¹ * A)^2 := by
    rw [mul_assoc, mul_add, mul_sub, mul_smul_comm, nonsing_inv_mul _ (unitdet hh)]
    simp only [add_mul,mul_sub,smul_mul_assoc,mul_smul_comm,mul_one,one_mul,smul_add,smul_smul,pow_two]
    abel
  rw [hh.inv.isHermitian.eq,ht,trace_sub,trace_smul,Complex.sub_re,Complex.smul_re,
    ← cartanSq_hermitian H A ha] at he
  simpa [mul_comm] using sub_nonneg.mp he

end ZilberPink.Energy.Hermitian
