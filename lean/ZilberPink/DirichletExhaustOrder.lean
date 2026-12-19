import ZilberPink.ZVFunctional

/-!
# Order estimates for the Hermitian energy norm

Inverting a positive matrix reverses the order. The
squared norm decreases with the metric and increases
with a positive semidefinite tangent argument.
-/

namespace ZilberPink.Energy.Dirichlet

open Matrix Hermitian
open scoped MatrixOrder ComplexOrder

noncomputable section

variable {r : ℕ} {H K A B : Mat r}

theorem unitdet (h : H.PosDef) : IsUnit H.det := (isUnit_iff_isUnit_det _).mp h.isUnit

theorem inv_scale (h : H.PosDef) {t : ℝ} (ht : t ≠ 0) : (t • H)⁻¹ = t⁻¹ • H⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [smul_mul_assoc,mul_smul_comm,smul_smul,mul_inv_cancel₀ ht,one_smul,mul_nonsing_inv _ (unitdet h)]

theorem inv_mono (h : H.PosDef) (k : K.PosDef) (hHK : H ≤ K) : K⁻¹ ≤ H⁻¹ := by
  let B := H⁻¹ - K⁻¹
  have hb : Bᴴ = B := (h.inv.isHermitian.sub k.inv.isHermitian).eq
  have hp := (h.posSemidef.mul_mul_conjTranspose_same B).add
    ((Matrix.le_iff.mp hHK).mul_mul_conjTranspose_same K⁻¹)
  rw [hb,k.inv.isHermitian.eq] at hp
  have he : B * H * B + K⁻¹ * (K-H) * K⁻¹ = B := by
    simp only [B,mul_sub,sub_mul,nonsing_inv_mul _ (unitdet h),nonsing_inv_mul _ (unitdet k),
      one_mul,mul_assoc,mul_nonsing_inv _ (unitdet h),mul_one]
    abel
  rw [he] at hp
  exact hp

theorem trace_both_nonneg (h : H.PosSemidef) (k : K.PosSemidef) : 0 ≤ (H*K).trace.re := by
  obtain ⟨B,hb⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
  rw [hb,star_eq_conjTranspose,mul_assoc,trace_mul_comm Bᴴ]
  exact (Complex.nonneg_iff.mp (k.mul_mul_conjTranspose_same B).trace_nonneg).1

theorem trace_left_mono (hk : H ≤ K) (ha : A.PosSemidef) : (H*A).trace.re ≤ (K*A).trace.re := by
  have h := trace_both_nonneg (Matrix.le_iff.mp hk) ha
  rw [sub_mul,trace_sub,Complex.sub_re,sub_nonneg] at h
  exact h

theorem trace_four_mono (h : H.PosSemidef) (k : K.PosSemidef) (hle : H ≤ K) (X : Mat r) :
    (H*X*H*Xᴴ).trace.re ≤ (K*X*K*Xᴴ).trace.re := by
  have h₁ := trace_left_mono hle (h.mul_mul_conjTranspose_same X)
  have h₂ := trace_left_mono hle (k.conjTranspose_mul_mul_same X)
  calc
    _ ≤ (K*X*H*Xᴴ).trace.re := by simpa only [mul_assoc] using h₁
    _ ≤ _ := by
      rw [mul_assoc (K*X),trace_mul_comm (K*X) (H*Xᴴ),mul_assoc (K*X),trace_mul_comm (K*X) (K*Xᴴ)]
      simpa only [mul_assoc] using h₂

theorem cartanSq_anti (h : H.PosDef) (k : K.PosDef) (hle : H ≤ K) (X : Mat r) :
    cartanSq K X ≤ cartanSq H X :=
  trace_four_mono k.inv.posSemidef h.inv.posSemidef (inv_mono h k hle) X

theorem cartanSq_mono (h : H.PosDef) (ha : A.PosSemidef) (hb : B.PosSemidef) (hle : A ≤ B) :
    cartanSq H A ≤ cartanSq H B := by
  have he := trace_four_mono ha hb hle H⁻¹
  rw [h.inv.isHermitian.eq,trace_mul_comm (A*H⁻¹*A),trace_mul_comm (B*H⁻¹*B)] at he
  simpa only [cartanSq,ha.isHermitian.eq,hb.isHermitian.eq,mul_assoc] using he

theorem cartanSq_self (h : H.PosDef) : cartanSq H H = r := by
  rw [cartanSq_hermitian H H h.isHermitian,nonsing_inv_mul _ (unitdet h),one_pow]
  simp

theorem cartanSq_scale (h : H.PosDef) (A : Mat r) {s : ℝ} (hs : s ≠ 0) :
    cartanSq (s • H) A = s⁻¹^2 * cartanSq H A := by
  simp [cartanSq,inv_scale h hs,trace_smul,pow_two,mul_assoc]

theorem cartanSq_add (h : H.PosDef) (A B : Mat r) :
    cartanSq H (A+B) ≤ 2 * (cartanSq H A + cartanSq H B) := by
  have ht := cartanSq_nonneg h (A-B)
  simp only [cartanSq,conjTranspose_add,conjTranspose_sub,mul_add,add_mul,mul_sub,sub_mul,
    trace_add,trace_sub,Complex.add_re,Complex.sub_re] at ht ⊢
  linarith only [ht]

end
end ZilberPink.Energy.Dirichlet
