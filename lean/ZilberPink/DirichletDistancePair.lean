import ZilberPink.DirichletHarmonicSquare

/-!
# A weighted Frobenius inner product for two metrics
-/

namespace ZilberPink.Energy.Dirichlet.TraceDistance

open Matrix Hermitian
open scoped Matrix.Norms.Frobenius ComplexOrder
noncomputable section

variable {r : ℕ} {H K L A B C : Mat r}

def pair (H K X Y : Mat r) := (H⁻¹ * Xᴴ * K * Y).trace.re

theorem pair_symm (h : H.PosDef) (k : K.PosDef) (X Y : Mat r) : pair H K X Y = pair H K Y X := by
  have he := trace_conjTranspose (H⁻¹ * Xᴴ * K * Y)
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
    k.isHermitian.eq,h.inv.isHermitian.eq,← mul_assoc,← mul_assoc,trace_mul_comm _ H⁻¹] at he
  simpa only [pair,mul_assoc,Complex.star_def,Complex.conj_re] using congrArg Complex.re he.symm

theorem pair_add (H K X Y Z : Mat r) : pair H K X (Y+Z) = pair H K X Y + pair H K X Z := by
  simp only [pair,mul_add,trace_add,Complex.add_re]

theorem pair_scale (H K X Y : Mat r) (s : ℝ) : pair H K X (s • Y) = s * pair H K X Y := by
  simp only [pair,mul_smul_comm,trace_smul,Complex.smul_re,smul_eq_mul]

theorem pair_one (H K X : Mat r) : pair H K 1 X = (H⁻¹ * K * X).trace.re := by
  rw [pair,conjTranspose_one,mul_one]

theorem pair_ratio (h : H.PosDef) (k : K.PosDef) (X : Mat r) : pair H K (K⁻¹ * H) X = X.trace.re := by
  rw [pair,conjTranspose_mul,h.isHermitian.eq,k.inv.isHermitian.eq,
    ← mul_assoc,nonsing_inv_mul _ (unitdet h),one_mul,nonsing_inv_mul _ (unitdet k),one_mul]

theorem norm_sq (X : Mat r) : ‖X‖^2 = (X * Xᴴ).trace.re := by
  rw [← frobeniusSq_trace,frobenius_norm_def,← Real.sqrt_eq_rpow]
  simp only [Real.rpow_two]
  rw [Real.sq_sqrt (by positivity),frobeniusSq,Fintype.sum_prod_type]

theorem pair_gram (h : IsUnit A.det) (B X : Mat r) :
    pair (Aᴴ * A) (Bᴴ * B) X X = ‖B * X * A⁻¹‖^2 := by
  have he : (Aᴴ * A)⁻¹ = A⁻¹ * (A⁻¹)ᴴ := by
    apply Matrix.inv_eq_right_inv
    rw [mul_assoc,← mul_assoc A,mul_nonsing_inv _ h,one_mul,← conjTranspose_mul,nonsing_inv_mul _ h,
      conjTranspose_one]
  rw [pair,he,norm_sq,trace_mul_comm (B*X*A⁻¹),conjTranspose_mul,conjTranspose_mul]
  simp only [mul_assoc]
  rw [trace_mul_comm A⁻¹]
  simp only [mul_assoc]

theorem pair_nonneg (h : H.PosDef) (k : K.PosDef) (X : Mat r) : 0 ≤ pair H K X X := by
  obtain ⟨A,hA,rfl⟩ := exists_gram h
  obtain ⟨B,_,rfl⟩ := exists_gram k
  rw [pair_gram hA]
  positivity

theorem pair_zero (h : H.PosDef) (k : K.PosDef) {X : Mat r} (he : pair H K X X = 0) : X = 0 := by
  obtain ⟨A,hA,rfl⟩ := exists_gram h
  obtain ⟨B,hB,rfl⟩ := exists_gram k
  rw [pair_gram hA,sq_eq_zero_iff,norm_eq_zero] at he
  calc
    X = B⁻¹ * (B * X * A⁻¹) * A := by
      rw [← mul_assoc,← mul_assoc,nonsing_inv_mul _ hB,one_mul,mul_assoc,nonsing_inv_mul _ hA,mul_one]
    _ = 0 := by rw [he,mul_zero,zero_mul]

theorem pair_mul_le (h : H.PosDef) (k : K.PosDef) (l : L.PosDef) (X Y : Mat r) :
    pair H L (X*Y) (X*Y) ≤ pair K L X X * pair H K Y Y := by
  obtain ⟨A,hA,rfl⟩ := exists_gram h
  obtain ⟨B,hB,rfl⟩ := exists_gram k
  obtain ⟨C,_,rfl⟩ := exists_gram l
  rw [pair_gram hA,pair_gram hB,pair_gram hA,← mul_pow]
  have he : C * (X * Y) * A⁻¹ = (C * X * B⁻¹) * (B * Y * A⁻¹) := by
    simp only [mul_assoc,← mul_assoc B⁻¹ B,nonsing_inv_mul _ hB,one_mul]
  rw [he]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_mul_le _ _) _

end
end ZilberPink.Energy.Dirichlet.TraceDistance
