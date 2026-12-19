import ZilberPink.DirichletHarmonicSquare
import ZilberPink.DirichletExhaustBlend

/-!
# Rational comparison along a pencil of positive matrices
-/

namespace ZilberPink.Energy.Dirichlet.Comparison

open Matrix Hermitian Set
open scoped ComplexOrder
noncomputable section

variable {r : ℕ} {H K A B a b : Mat r} {s : ℝ}

def left (s : ℝ) (H K : Mat r) := (blend s K H)⁻¹ * H
def right (s : ℝ) (H K : Mat r) := (blend s K H)⁻¹ * K
def test (s : ℝ) (H K : Mat r) := right s H K - left s H K

theorem interpolate (h : H.PosDef) (k : K.PosDef) (hs : s ∈ Icc 0 1) :
    (1-s) • left s H K + s • right s H K = 1 := by
  rw [add_comm,left,right,← mul_smul_comm,← mul_smul_comm,← mul_add]
  exact nonsing_inv_mul _ (unitdet (blend_pos k h hs))

theorem comm (he : (1-s) • a + s • b = 1) (hs : s ≠ 0) : a * b = b * a := by
  have hb : b = s⁻¹ • (1 - (1-s) • a) := by
    rw [← he,add_sub_cancel_left,inv_smul_smul₀ hs]
  rw [hb,mul_smul_comm,smul_mul_assoc,mul_sub,sub_mul,mul_one,one_mul,mul_smul_comm,smul_mul_assoc]

theorem adjoints (h : H.PosDef) (k : K.PosDef) (hs : s ∈ Icc 0 1) :
    Dual H (left s H K) (left s H K) ∧ H * right s H K = (left s H K)ᴴ * K := by
  have hb := (blend_pos k h hs).inv.isHermitian.eq
  simp only [Dual,left,right,conjTranspose_mul,h.isHermitian.eq,hb,mul_assoc,and_self]

def timeValue (s : ℝ) (H K A B : Mat r) := ((B*B - A*A) * (s • right s H K)).trace.re
def timeRate (s : ℝ) (H K A B : Mat r) := ((B*B - A*A) * left s H K * right s H K).trace.re
def fieldRate (s : ℝ) (H K A B : Mat r) :=
  right s H K * B * left s H K - left s H K * A * right s H K

theorem lower (h : H.PosDef) (k : K.PosDef) (hA : Dual H A A) (hB : Dual K B B) (hs : s ∈ Ioc 0 1) :
    2 * (A * fieldRate s H K A B).trace.re ≤ timeRate s H K A B := by
  have he := interpolate h k ⟨hs.1.le,hs.2⟩
  obtain ⟨ha,hb⟩ := adjoints h k ⟨hs.1.le,hs.2⟩
  have h₁ := pure_square h hA ha hs he
  have h₂ := mixed_square h k hA hB hb (comm he hs.1.ne')
  simp only [fieldRate,timeRate,mul_sub,sub_mul,trace_sub,Complex.sub_re,← mul_assoc]
  linarith only [h₁,h₂]

theorem test_cancel (he : (1-s) • a + s • b = 1) :
    1 - s • (b-a) = a ∧ 1 + (1-s) • (b-a) = b := by
  rw [← he]
  constructor <;> module

theorem field_identity (he : (1-s) • a + s • b = 1) (A B : Mat r) :
    -(s • (b*B) + (1-s) • (a*A)) * (b-a) + (b*B - a*A) = b*B*a - a*A*b := by
  calc
    _ = b*B*(1 - s • (b-a)) - a*A*(1 + (1-s) • (b-a)) := by
      simp only [mul_one,mul_smul_comm,smul_mul_assoc,mul_sub,mul_add,add_mul,neg_mul]
      module
    _ = _ := by rw [(test_cancel he).1,(test_cancel he).2]

theorem time_zero (H K A B : Mat r) : timeValue 0 H K A B = 0 := by simp [timeValue]

theorem time_one (H A B : Mat r) (k : K.PosDef) :
    timeValue 1 H K A B = (B*B).trace.re - (A*A).trace.re := by
  simp [timeValue,right,blend,nonsing_inv_mul _ (unitdet k)]

end
end ZilberPink.Energy.Dirichlet.Comparison
