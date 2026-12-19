import Mathlib.Analysis.Matrix.PosDef
import ZilberPink.AATMetric
import ZilberPink.WeilTransport

/-!
# An entry bound from a positive Hermitian matrix

The determinant of the Gram matrix of a coordinate vector
and an arbitrary vector gives the Cauchy inequality.
-/

namespace ZilberPink.Coordinates.Tensor

open scoped ComplexOrder

variable {ι : Type} [Fintype ι] {A : Matrix ι ι ℂ}

theorem coordinate_gram (h : A.PosSemidef) (v : ι → ℂ) (i : ι) :
    ‖A.mulVec v i‖^2 ≤ (A i i).re * (dotProduct (star v) (A.mulVec v)).re := by
  classical
  let w : Fin 2 → ι → ℂ := ![Pi.single i 1,v]
  let B : Matrix ι (Fin 2) ℂ := fun l k => w k l
  let G := B.conjTranspose * (A * B)
  have hG : G.PosSemidef := by
    rw [show G = B.conjTranspose * A * B from (Matrix.mul_assoc ..).symm]
    exact h.conjTranspose_mul_mul_same B
  have he (k l) : G k l = dotProduct (star (w k)) (A.mulVec (w l)) := rfl
  have ha : G 0 0 = A i i := by rw [he]; simp [w,Pi.star_single]
  have hb : G 0 1 = A.mulVec v i := by rw [he]; simp [w,Pi.star_single]
  have hc : G 1 0 = star (G 0 1) := (hG.isHermitian.apply 1 0).symm
  have hd : G 1 1 = dotProduct (star v) (A.mulVec v) := he 1 1
  have hp : 0 ≤ G.det.re := (Complex.nonneg_iff.mp hG.det_nonneg).1
  have hi : (A i i).im = 0 := (Complex.nonneg_iff.mp h.diag_nonneg).2.symm
  rw [Matrix.det_fin_two,ha,hc,hb,hd,Complex.star_def,Complex.mul_conj,← Complex.sq_norm,
    Complex.sub_re,Complex.ofReal_re,Complex.mul_re,hi,zero_mul,sub_zero,sub_nonneg] at hp
  exact hp

omit [Fintype ι] in
theorem norm_diag_of_posSemidef (h : A.PosSemidef) (i : ι) : ‖A i i‖ = (A i i).re := by
  have hh := Complex.nonneg_iff.mp (h.diag_nonneg (i := i))
  have he : A i i = ((A i i).re : ℂ) := Complex.ext rfl hh.2.symm
  conv_lhs => rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hh.1]

end ZilberPink.Coordinates.Tensor
