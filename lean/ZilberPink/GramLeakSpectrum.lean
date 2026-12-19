import ZilberPink.GramLeakComposition
import Mathlib.Analysis.CStarAlgebra.Matrix

namespace ZilberPink.GramLeak

open Set Function Filter
open scoped Topology
noncomputable section

open Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]

/-- Square of each singular value, padded to the output dimension. -/
def square (T : Matrix I J ℂ) := (isHermitian_mul_conjTranspose_self T).eigenvalues

theorem square_nonneg (T : Matrix I J ℂ) (i : I) : 0 ≤ square T i :=
  (posSemidef_self_mul_conjTranspose T).eigenvalues_nonneg i

theorem logVol_eq_sum (T : Matrix I J ℂ) : logVol T = (∑ i, Real.log (1+square T i)) / 2 := by
  unfold logVol mass
  rw [det_add_one (posSemidef_self_mul_conjTranspose T)]
  change Real.log (∏ i, (1+square T i)) / 2 = _
  rw [Real.log_prod (fun i _ => (add_pos_of_pos_of_nonneg zero_lt_one (square_nonneg T i)).ne')]

/-- The sum of the positive logarithms of the singular values. -/
def positive (T : Matrix I J ℂ) := (∑ i, Real.log (max 1 (square T i))) / 2

theorem positive_nonneg (T : Matrix I J ℂ) : 0 ≤ positive T :=
  div_nonneg (Finset.sum_nonneg fun _ _ => Real.log_nonneg (le_max_left ..)) (by norm_num)

theorem positive_le (T : Matrix I J ℂ) : positive T ≤ logVol T := by
  rw [logVol_eq_sum,positive]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => ?_) (by norm_num)
  exact Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left ..))
    (max_le (le_add_of_nonneg_right (square_nonneg T i)) (le_add_of_nonneg_left zero_le_one))

theorem logVol_le_positive (T : Matrix I J ℂ) :
    logVol T ≤ positive T + Fintype.card I * Real.log 2 / 2 := by
  have hi (i : I) : Real.log (1+square T i) ≤ Real.log (max 1 (square T i)) + Real.log 2 := by
    rw [← Real.log_mul (by positivity) (by norm_num)]
    exact Real.log_le_log (add_pos_of_pos_of_nonneg zero_lt_one (square_nonneg T i))
      (by linarith [le_max_left 1 (square T i),le_max_right 1 (square T i)])
  rw [logVol_eq_sum,positive,← add_div]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  simpa only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)

variable [DecidableEq J]

theorem square_le (T : Matrix I J ℂ) (i : I) : square T i ≤ ‖T‖^2 := by
  let H := isHermitian_mul_conjTranspose_self T
  have h := (T*Tᴴ).l2_opNorm_mulVec (H.eigenvectorBasis i)
  rw [H.mulVec_eigenvectorBasis] at h
  change ‖square T i • H.eigenvectorBasis i‖ ≤ _ at h
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (square_nonneg T i),H.eigenvectorBasis.orthonormal.1,
    mul_one,mul_one] at h
  refine h.trans ((T.l2_opNorm_mul Tᴴ).trans_eq ?_)
  rw [l2_opNorm_conjTranspose,pow_two]

theorem positive_bound (T : Matrix I J ℂ) {B : ℝ} (hB : 1 ≤ B) (hT : ‖T‖ ≤ B) :
    positive T ≤ Fintype.card I * Real.log B := by
  have hi (i : I) : Real.log (max 1 (square T i)) ≤ 2*Real.log B := by
    have h : max 1 (square T i) ≤ B^2 :=
      max_le (one_le_pow₀ hB) ((square_le T i).trans (pow_le_pow_left₀ (norm_nonneg _) hT _))
    simpa only [Real.log_pow,Nat.cast_ofNat] using Real.log_le_log (by positivity) h
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  unfold positive
  linarith

end
end ZilberPink.GramLeak
