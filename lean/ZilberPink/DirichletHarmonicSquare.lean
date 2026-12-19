import ZilberPink.DirichletDual
import ZilberPink.DirichletExhaustOrder

/-!
# Two trace squares for comparing positive metrics

Write $A$ and $B$ for velocities self-adjoint for $H$ and
$K$. The two maps $a$ and $b$ are mutual adjoints from
the $H$-metric to the $K$-metric and back. Positivity
of the squared norm of $aA-Ba$ bounds the mixed term.
-/

namespace ZilberPink.Energy.Dirichlet.Comparison

open Matrix Hermitian
open scoped ComplexOrder
noncomputable section

variable {r : ℕ} {H K A B a b X Y : Mat r}

theorem mixed_nonneg (h : H.PosDef) (k : K.PosDef) (he : H * Y = Xᴴ * K) :
    0 ≤ (Y * X).trace.re := by
  have hh := trace_both_nonneg h.inv.posSemidef (k.posSemidef.conjTranspose_mul_mul_same X)
  rw [← he,← mul_assoc,← mul_assoc,nonsing_inv_mul _ (unitdet h),one_mul] at hh
  exact hh

theorem mixed_square (h : H.PosDef) (k : K.PosDef) (hA : Dual H A A) (hB : Dual K B B)
    (hxy : H * b = aᴴ * K) (hab : a * b = b * a) :
    2 * (A * b * B * a).trace.re ≤ (A * A * a * b).trace.re + (B * B * a * b).trace.re := by
  have he : H * (A * b - b * B) = (a * A - B * a)ᴴ * K := by
    rw [mul_sub,conjTranspose_sub,sub_mul,conjTranspose_mul,conjTranspose_mul,
      ← mul_assoc H A,hA,mul_assoc,← mul_assoc H b,hxy]
    simp only [mul_assoc,show K * B = Bᴴ * K from hB]
  have hs := mixed_nonneg h k he
  have h₁ : (A * b * (a * A)).trace = (A * A * a * b).trace := by
    rw [← mul_assoc,trace_mul_comm (A*b*a)]
    simp only [mul_assoc,hab]
  have h₂ : (b * B * (B * a)).trace = (B * B * a * b).trace := by
    rw [mul_assoc b,trace_mul_comm b]
    simp only [mul_assoc]
  have h₃ : (b * B * (a * A)).trace = (A * b * B * a).trace := by
    rw [← mul_assoc,trace_mul_comm (b*B*a)]
    simp only [mul_assoc]
  rw [sub_mul,mul_sub,mul_sub,trace_sub,trace_sub,trace_sub,h₁,h₂,h₃,← mul_assoc (A*b) B a] at hs
  simp only [Complex.sub_re] at hs
  linarith only [hs]

theorem self_square (h : H.PosDef) (hA : Dual H A A) (ha : Dual H a a) :
    (A * a * A * a).trace.re ≤ (A * A * a * a).trace.re := by
  have hs := (hA.bracket ha).pos h
  have h₁ : (A * a * (a * A)).trace = (A * A * a * a).trace := by
    rw [← mul_assoc,trace_mul_comm (A*a*a)]
    simp only [mul_assoc]
  have h₂ : (a * A * (A * a)).trace = (A * A * a * a).trace := by
    rw [mul_assoc a,trace_mul_comm a]
    simp only [mul_assoc]
  have h₃ : (a * A * (a * A)).trace = (A * a * A * a).trace := by
    rw [mul_assoc a,trace_mul_comm a]
    simp only [mul_assoc]
  simp only [trPair,bracket,sub_mul,mul_sub,trace_sub,h₁,h₂,h₃,Complex.sub_re] at hs
  rw [← mul_assoc (A*a) A a] at hs
  linarith only [hs]

theorem pure_square (h : H.PosDef) (hA : Dual H A A) (ha : Dual H a a) {s : ℝ}
    (hs : s ∈ Set.Ioc 0 1) (he : (1-s) • a + s • b = 1) :
    (A * A * a * b).trace.re ≤ (A * a * A * b).trace.re := by
  have h₁ (U : Mat r) : (1-s) * (U*a).trace.re + s * (U*b).trace.re = U.trace.re := by
    have hx := congrArg (fun X => (U*X).trace.re) he
    simpa only [mul_add,mul_one,mul_smul_comm,trace_add,trace_smul,Complex.add_re,Complex.smul_re,smul_eq_mul] using hx
  have hh := h₁ (A*A*a)
  have ht := h₁ (A*a*A)
  rw [trace_mul_comm (A*a) A,← mul_assoc A A a] at ht
  have hb := mul_le_mul_of_nonneg_left (self_square h hA ha) (sub_nonneg.mpr hs.2)
  apply le_of_mul_le_mul_left _ hs.1
  linarith only [hh,ht,hb]

end
end ZilberPink.Energy.Dirichlet.Comparison
