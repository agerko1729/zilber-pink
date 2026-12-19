import ZilberPink.DirichletTrace

/-!
# The real structure on the complexified tangent space

In a flat frame the adjoint of A for the metric H is
H⁻¹ Aᴴ H. The trace pairing with this adjoint is nonnegative.
-/

namespace ZilberPink.Energy.Dirichlet

open Filter Matrix Hermitian
open scoped Topology Matrix.Norms.Frobenius ComplexOrder

noncomputable section

variable {r : ℕ} {H A B C D : Mat r}

def Dual (H A B : Mat r) : Prop := H * B = Aᴴ * H

namespace Dual

theorem symm (h : Dual H A B) (hh : H.IsHermitian) : Dual H B A := by
  have ht := congrArg Matrix.conjTranspose h
  simpa only [Dual,conjTranspose_mul,conjTranspose_conjTranspose,hh.eq] using ht.symm

theorem add (h : Dual H A B) (k : Dual H C D) : Dual H (A+C) (B+D) := by
  unfold Dual at *
  rw [mul_add,conjTranspose_add,add_mul,h,k]

theorem sub (h : Dual H A B) (k : Dual H C D) : Dual H (A-C) (B-D) := by
  unfold Dual at *
  rw [mul_sub,conjTranspose_sub,sub_mul,h,k]

theorem scale (h : Dual H A B) (c : ℂ) : Dual H (c • A) (star c • B) := by
  unfold Dual at *
  rw [mul_smul_comm,conjTranspose_smul,smul_mul_assoc,h]

theorem mul (h : Dual H A B) (k : Dual H C D) : Dual H (A*C) (D*B) := by
  unfold Dual at *
  rw [conjTranspose_mul,← mul_assoc,k,mul_assoc,h,mul_assoc]

theorem bracket (h : Dual H A B) (k : Dual H C D) : Dual H (bracket A C) (bracket D B) :=
  (h.mul k).sub (k.mul h)

theorem eq (h : Dual H A B) (hu : IsUnit H.det) : B = H⁻¹ * Aᴴ * H := by
  rw [mul_assoc,← h,← mul_assoc,nonsing_inv_mul _ hu,one_mul]

theorem trace (h : Dual H A B) (hu : IsUnit H.det) : B.trace = star A.trace := by
  rw [h.eq hu,trace_mul_comm (H⁻¹ * Aᴴ),← mul_assoc,mul_nonsing_inv _ hu,one_mul,trace_conjTranspose]

theorem pair (h : Dual H A B) (k : Dual H C D) (hu : IsUnit H.det) :
    trPair D B = star (trPair A C) := (h.mul k).trace hu

theorem pos (h : Dual H A B) (hh : H.PosDef) : 0 ≤ (trPair A B).re := by
  have hu := (isUnit_iff_isUnit_det _).mp hh.isUnit
  have he : (trPair A B).re = cartanSq H (H*A) := by
    rw [trPair,h.eq hu,cartanSq,conjTranspose_mul,hh.isHermitian.eq,← mul_assoc H⁻¹ H,
      nonsing_inv_mul _ hu,one_mul]
    simp only [mul_assoc]
  rw [he]
  exact cartanSq_nonneg hh _

theorem of_inverse_mul (hh : H.IsHermitian) (hu : IsUnit H.det) (he : Aᴴ = B) :
    Dual H (H⁻¹*A) (H⁻¹*B) := by
  rw [Dual,conjTranspose_mul,hh.inv.eq,he,← mul_assoc,mul_nonsing_inv _ hu,one_mul,
    mul_assoc,nonsing_inv_mul _ hu,mul_one]

end Dual

end
end ZilberPink.Energy.Dirichlet
