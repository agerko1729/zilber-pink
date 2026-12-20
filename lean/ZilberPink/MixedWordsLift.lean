import ZilberPink.MixedWordsQuat
import ZilberPink.MixedWordsScalar

/-!
# Signed quaternion lifts and splitting two trace sums
-/

namespace ZilberPink.Fuchsian.MixedWords

open Coordinates Matrix FrickeSpin
noncomputable section

structure Lifted (A : Mat 3) (q : H) : Prop where
  unit : Quaternion.normSq q = 1
  eq : ∃ c : ℂ, c^2 = 1 ∧ A = c • spin q

variable {A B : Mat 3} {q p : H}

theorem lift_exists (h : A.transpose * A = 1) : ∃ q, Lifted A q := by
  obtain ⟨c,q,hc,hq,he⟩ := lift_of_orthogonal h
  exact ⟨q,hq,c,hc,he⟩

theorem lifted_one : Lifted 1 1 := ⟨by simp,1,by simp,by simp [spin_one]⟩

theorem Lifted.mul (h : Lifted A q) (k : Lifted B p) : Lifted (A*B) (q*p) := by
  obtain ⟨c,hc,he⟩ := h.eq
  obtain ⟨d,hd,hf⟩ := k.eq
  refine ⟨by rw [map_mul,h.unit,k.unit,mul_one],c*d,by rw [mul_pow,hc,hd,mul_one],?_⟩
  rw [he,hf,smul_mul_assoc,mul_smul_comm,smul_smul,spin_mul]

theorem Lifted.reverse (h : Lifted A q) (hb : B*A=1) : Lifted B (star q) := by
  obtain ⟨c,hc,he⟩ := h.eq
  refine ⟨by rw [Quaternion.normSq_star,h.unit],c,hc,?_⟩
  have ht : A * (c • spin (star q)) = 1 := by
    rw [he,smul_mul_assoc,mul_smul_comm,smul_smul,← spin_mul,← pow_two,hc,one_smul,
      Quaternion.self_mul_star,h.unit,Quaternion.coe_one,spin_one]
  rw [← mul_one B,← ht,← mul_assoc,hb,one_mul]

theorem Lifted.algebraic (h : Lifted A q) : IsAlgebraic ℚ A.trace ↔ IsAlgebraic ℚ q.re := by
  obtain ⟨c,hc,he⟩ := h.eq
  have ha : IsAlgebraic ℚ c := IsAlgebraic.of_pow (n:=2) (by decide) (hc.symm ▸ isAlgebraic_one)
  rw [he,trace_smul,spin_trace,h.unit,smul_eq_mul]
  constructor
  · intro h
    apply IsAlgebraic.of_pow (n:=2) (by decide)
    rw [show q.re^2 = ((c*(c*(4*q.re^2-1)))+1)*(4:ℂ)⁻¹ by
      rw [← mul_assoc,← pow_two,hc,one_mul];ring]
    exact ((ha.mul h).add isAlgebraic_one).mul four.inv
  exact fun h => ha.mul ((four.mul (h.pow 2)).sub isAlgebraic_one)

theorem trace_square (h : A.transpose*A = 1) :
    ∃ u, IsAlgebraic ℚ u ∧ (A*A).trace = A.trace^2-u*A.trace := by
  obtain ⟨c,q,hc,hq,he⟩ := lift_of_orthogonal h
  refine ⟨2*c,two.mul (IsAlgebraic.of_pow (n:=2) (by decide) (hc.symm ▸ isAlgebraic_one)),?_⟩
  rw [he,smul_mul_assoc,mul_smul_comm,smul_smul,← spin_mul,← pow_two,hc,one_smul,spin_trace,
    trace_smul,spin_trace,map_mul,hq,mul_one,re_square q hq,smul_eq_mul,mul_pow,hc]
  linear_combination 2*(4*q.re^2-1)*hc

theorem split_trace (ha : A.transpose*A = 1) (hb : B.transpose*B = 1)
    (h : IsAlgebraic ℚ (A.trace+B.trace)) (k : IsAlgebraic ℚ ((A*A).trace+(B*B).trace)) :
    IsAlgebraic ℚ A.trace ∧ IsAlgebraic ℚ B.trace := by
  obtain ⟨u,hu,he⟩ := trace_square ha
  obtain ⟨v,hv,hf⟩ := trace_square hb
  rw [he,hf] at k
  exact algebraic_sum hu hv h (by convert k using 1;ring)

end
end ZilberPink.Fuchsian.MixedWords
