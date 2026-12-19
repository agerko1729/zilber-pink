import ZilberPink.DirichletExhaustOrder

namespace ZilberPink.GramVolume

open Set Function Filter
open scoped Topology
noncomputable section

open Matrix Energy.Hermitian
open scoped ComplexOrder
variable {r : ℕ}

private theorem trace_sq (A : Mat r) : |A.trace.re|^2 ≤ r*frobeniusSq A := by
  have ha : |A.trace.re| ≤ ∑ i, ‖A i i‖ := (Complex.abs_re_le_norm _).trans (norm_sum_le _ _)
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin r => (1:ℝ)) (fun i => ‖A i i‖)
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hc
  refine ((pow_le_pow_left₀ (abs_nonneg _) ha 2).trans hc).trans ?_
  unfold frobeniusSq
  rw [Fintype.sum_prod_type]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
    Finset.single_le_sum (fun j _ => sq_nonneg ‖A i j‖) (Finset.mem_univ i)) (Nat.cast_nonneg _)

theorem trace_bound {H : Mat r} (h : H.PosDef) (V : Mat r) :
    |(H⁻¹*V).trace.re| ≤ Real.sqrt (r*cartanSq H V) := by
  apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (cartanSq_nonneg h _))]
  obtain ⟨B,hB,rfl⟩ := exists_gram h
  have he : (Bᴴ*B)⁻¹ = B⁻¹*(B⁻¹)ᴴ := by
    apply Matrix.inv_eq_right_inv
    rw [mul_assoc,← mul_assoc B,mul_nonsing_inv _ hB,one_mul,← conjTranspose_mul,
      nonsing_inv_mul _ hB,conjTranspose_one]
  rw [cartanSq_gram hB,he,mul_assoc,trace_mul_comm B⁻¹]
  exact trace_sq _

end
end ZilberPink.GramVolume
