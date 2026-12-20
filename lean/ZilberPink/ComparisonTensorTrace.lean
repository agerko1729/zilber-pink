import ZilberPink.MetricCompact
import ZilberPink.DetectorPairing

/-!
# A metric bound for linear maps between Hermitian spaces

The squared operator norm is bounded by the trace of the
composite with the adjoint. For compatible twists of two
polarizations that trace is independent of the twists.
-/

namespace ZilberPink.MetricCompact

open Matrix
open scoped ComplexOrder MatrixOrder
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]

private def size (v : I → ℂ) : ℝ := ∑ i, ‖v i‖^2

private theorem re_self (x : ℂ) : (star x * x).re = ‖x‖^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply,Complex.mul_re]
  simp

private theorem size_gram (B : Matrix J I ℂ) (v : I → ℂ) :
    quadratic (Bᴴ * B) v = size (B.mulVec v) := by
  rw [quadratic,← mulVec_mulVec,dotProduct_mulVec,← star_mulVec]
  simp only [size,dotProduct,Complex.re_sum,Pi.star_apply,re_self]

private theorem size_bound (B : Matrix J I ℂ) (v : I → ℂ) :
    size (B.mulVec v) ≤ (Bᴴ*B).trace.re * size v := by
  have he : (Bᴴ*B).trace.re = ∑ j, ∑ i, ‖B j i‖^2 := by
    simp only [trace,diag_apply,mul_apply,conjTranspose_apply,Complex.re_sum,re_self]
    rw [Finset.sum_comm]
  rw [he,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  have hn : ‖B.mulVec v j‖ ≤ ∑ i, ‖B j i‖ * ‖v i‖ := by
    simpa only [mulVec,dotProduct,norm_mul] using norm_sum_le Finset.univ (fun i => B j i * v i)
  exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖B j i‖) (fun i => ‖v i‖))

variable [DecidableEq I] [DecidableEq J]

private theorem gram {A : Matrix I I ℂ} (ha : A.PosDef) :
    ∃ T : Matrix I I ℂ, IsUnit T.det ∧ A = Tᴴ * T := by
  obtain ⟨T,hT,he⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp ha.isStrictlyPositive
  exact ⟨T,(isUnit_iff_isUnit_det _).mp hT,he⟩

theorem quadratic_map {A : Matrix I I ℂ} {B : Matrix J J ℂ} (ha : A.PosDef) (hb : B.PosDef)
    (L : Matrix J I ℂ) (v : I → ℂ) :
    quadratic B (L.mulVec v) ≤ (A⁻¹ * Lᴴ * B * L).trace.re * quadratic A v := by
  obtain ⟨T,hT,rfl⟩ := gram ha
  obtain ⟨S,_,rfl⟩ := gram hb
  have he : (Tᴴ*T)⁻¹ = T⁻¹*(T⁻¹)ᴴ := by
    apply Matrix.inv_eq_right_inv
    rw [mul_assoc,← mul_assoc T,mul_nonsing_inv _ hT,one_mul,← conjTranspose_mul,
      nonsing_inv_mul _ hT,conjTranspose_one]
  let R := S*L*T⁻¹
  have ht : ((Tᴴ*T)⁻¹ * Lᴴ * (Sᴴ*S) * L).trace = (Rᴴ*R).trace := by
    simp only [he,R,conjTranspose_mul,Matrix.mul_assoc]
    rw [trace_mul_comm T⁻¹]
    simp only [Matrix.mul_assoc]
  have hv : R.mulVec (T.mulVec v) = S.mulVec (L.mulVec v) := by
    rw [mulVec_mulVec,mulVec_mulVec,show R = S*L*T⁻¹ from rfl,Matrix.mul_assoc,nonsing_inv_mul _ hT,Matrix.mul_one]
  rw [size_gram,size_gram,ht,← hv]
  exact size_bound R _

theorem quadratic_twist {P C : Matrix I I ℂ} {Q D : Matrix J J ℂ}
    (ha : (P*C).PosDef) (hb : (Q*D).PosDef) {L : Matrix J I ℂ} (he : L*C = D*L) (v : I → ℂ) :
    quadratic (Q*D) (L.mulVec v) ≤ (P⁻¹ * Lᴴ * Q * L).trace.re * quadratic (P*C) v := by
  have hC : IsUnit C.det := by
    have hd := (isUnit_iff_isUnit_det _).mp ha.isUnit
    rw [det_mul] at hd
    exact isUnit_of_mul_isUnit_right hd
  have ht : ((P*C)⁻¹ * Lᴴ * (Q*D) * L).trace = (P⁻¹ * Lᴴ * Q * L).trace := by
    simp only [Matrix.mul_inv_rev,Matrix.mul_assoc,← he]
    rw [trace_mul_comm C⁻¹]
    simp only [Matrix.mul_assoc,mul_nonsing_inv _ hC,Matrix.mul_one]
  rw [← ht]
  exact quadratic_map ha hb L v

end
end ZilberPink.MetricCompact
