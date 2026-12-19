import ZilberPink.ACQBounds
import ZilberPink.HodgeGrading

/-!
# Adjoints for a homogeneous limit

For a real infinitesimal isometry of the polarization
the Hodge adjoint is negative conjugation by the Weil
operator. Use the real part of the metric on vectors.
-/

namespace ZilberPink.Coordinates.SplitLimit

open Matrix WeightEstimate Set
open scoped ComplexOrder

noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {B N Y : Mat r}

def skew (Q : Matrix (Fin r) (Fin r) ℚ) (T : Mat r) : Prop :=
  T.map (starRingEnd ℂ) = T ∧ ∀ u v, pairing Q (T.mulVec u) v = -pairing Q u (T.mulVec v)

def sharp (w : ℤ) (a : Fin r → ℤ) (B T : Mat r) : Mat r :=
  -(torusOperator w a B (-Complex.I) * T * torusOperator w a B Complex.I)

def innerR (H : Mat r) (u v : Vec r) : ℝ := (dotProduct (star u) (H.mulVec v)).re

theorem inner_comm {H : Mat r} (hH : H.IsHermitian) (u v : Vec r) :
    innerR H u v = innerR H v u := by
  unfold innerR
  rw [← Complex.conj_re (dotProduct (star u) (H.mulVec v))]
  change (star (dotProduct (star u) (H.mulVec v))).re = _
  rw [star_dotProduct,star_star,star_mulVec,hH.eq,← dotProduct_mulVec]

theorem inner_sub (H : Mat r) (u v t : Vec r) :
    innerR H u (v-t) = innerR H u v - innerR H u t := by
  simp [innerR,mulVec_sub,dotProduct_sub]

theorem inner_scale (H : Mat r) (u v : Vec r) (c : ℝ) :
    innerR H u ((c : ℂ) • v) = c * innerR H u v := by
  simp [innerR,mulVec_smul,dotProduct_smul]

theorem inner_sq_sub {H : Mat r} (hH : H.IsHermitian) (u v : Vec r) (c : ℝ) :
    innerR H (u-(c:ℂ) • v) (u-(c:ℂ) • v) =
      innerR H u u - 2*c*innerR H v u + c^2*innerR H v v := by
  rw [inner_sub,inner_scale,inner_comm hH _ u,inner_sub,inner_scale,inner_comm hH (u-(c:ℂ) • v) v,inner_sub,inner_scale,
    inner_comm hH u v]
  ring

theorem inner_nonneg {H : Mat r} (hH : H.PosDef) (u : Vec r) : 0 ≤ innerR H u u :=
  (hH.posSemidef.dotProduct_mulVec_nonneg u).1

theorem inner_eq_zero {H : Mat r} (hH : H.PosDef) (u : Vec r) (he : innerR H u u = 0) : u = 0 := by
  by_contra hu
  exact (ne_of_gt (hH.dotProduct_mulVec_pos hu).1) he

theorem weil_cancel (hB : B.det ≠ 0) :
    torusOperator w a B Complex.I * torusOperator w a B (-Complex.I) = 1 := by
  rw [← torusOperator_mul w a B hB,mul_neg,Complex.I_mul_I,neg_neg]
  simpa using torusOperator_real w a B hB 1 one_ne_zero

theorem sharp_adjoint (hB : Polarized w a Q B) {T : Mat r} (h : skew Q T) (u v : Vec r) :
    innerR (weilForm w a Q B) (T.mulVec u) v =
      innerR (weilForm w a Q B) u ((sharp w a B T).mulVec v) := by
  let C := torusOperator w a B Complex.I
  have he : C * sharp w a B T = -(T * C) := by
    unfold C sharp
    rw [mul_neg,← mul_assoc,← mul_assoc,weil_cancel hB.basis,one_mul]
  have hf (u v : Vec r) : innerR (weilForm w a Q B) u v = (pairing Q (C.mulVec v) (star u)).re := by
    rw [innerR,weilForm,← mulVec_mulVec,dotProduct_transpose_mulVec,← pairing_eq_dotProduct]
  rw [hf,hf,star_action h.1,mulVec_mulVec,he,neg_mulVec,← mulVec_mulVec]
  rw [pairing_eq_dotProduct Q (-_),neg_dotProduct,← pairing_eq_dotProduct,h.2,neg_neg]

end
end ZilberPink.Coordinates.SplitLimit
