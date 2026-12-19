import ZilberPink.ACQEstimate

/-!
# Polarization bounds dual to the string estimates
-/

namespace ZilberPink.Coordinates.WeightEstimate

open DiskMetric Matrix
open scoped ComplexOrder

variable {r : ℕ} {a : Fin r → ℤ} {w : ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
  {H : ℂ → Mat r} {B A : Mat r}

private theorem gram_bound (hB : Polarized w a Q B) (u v : Vec r) :
    ‖dotProduct (star u) ((weilForm w a Q B).mulVec v)‖ ^ 2 ≤ sq w a Q B u * sq w a Q B v := by
  let f : Fin 2 → Vec r := ![u,v]
  let D : Matrix (Fin r) (Fin 2) ℂ := fun i j => f j i
  let G := D.conjTranspose * (weilForm w a Q B * D)
  have hp : G.PosSemidef := by
    rw [show G = D.conjTranspose * weilForm w a Q B * D from (Matrix.mul_assoc ..).symm]
    exact (weil_posDef hB).posSemidef.conjTranspose_mul_mul_same D
  have he := Tensor.coordinate_gram hp (Pi.single 1 1) 0
  simp only [Pi.star_single,star_one,mulVec_single_one,single_one_dotProduct,col_apply] at he
  exact he

private theorem dual_polarization (hB : Polarized w a Q B) (u v : Vec r) :
    dotProduct u ((weilForm w a Q B).mulVec (dual w a B v)) = pairing Q u v := by
  rw [weilForm,← mulVec_mulVec,dotProduct_transpose_mulVec,← pairing_eq_dotProduct,
    dual,mulVec_mulVec,← torusOperator_mul w a B hB.basis,Complex.I_mul_I,
    show (-1:ℂ) = ((-1:ℝ):ℂ) by norm_num,torusOperator_real w a B hB.basis (-1) (by norm_num),
    smul_mulVec,one_mulVec]
  unfold pairing
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.smul_apply,smul_eq_mul]
  rw [hB.parity i j]
  push_cast
  ac_rfl

theorem pairing_bound (hB : Polarized w a Q B) (u : Vec r) {v : Vec r} (hv : star v = v) :
    ‖pairing Q u v‖^2 ≤ sq w a Q B u * sq w a Q B v := by
  have hh := gram_bound hB u (dual w a B v)
  rw [dual_polarization hB,sq_dual hB hv] at hh
  have he : pairing Q (star u) v = star (pairing Q u v) := by
    have hr (i) : star (v i) = v i := congrFun hv i
    simp [pairing,hr]
  rwa [he,norm_star] at hh

theorem Shift.dual_string_bound (h : Shift w a Q H A) {v : Vec r} (hv : star v = v)
    {l j : ℕ} (hl : diff A (l+1) v = 0) (hj : j ≤ l) (K : ℝ) :
    ∃ b C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, b < z.im → |z.re| ≤ K → ∀ u,
      ‖pairing Q u (diff A j v)‖^2 ≤ sq w a Q (H z) u * (C * z.im ^ ((l:ℤ) - 2*j)) := by
  obtain ⟨b,C,hC,hb⟩ := h.string_bound hv hl hj K
  refine ⟨max 0 b,C,hC,fun z hz hk u => ?_⟩
  have hB := (h.horizontal z ((le_max_left _ _).trans_lt hz)).1
  exact (pairing_bound hB u (diff_real h.real hv j)).trans
    (mul_le_mul_of_nonneg_left (hb z ((le_max_right _ _).trans_lt hz) hk) (DiskMetric.sq_nonneg hB u))

end ZilberPink.Coordinates.WeightEstimate
