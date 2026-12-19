import ZilberPink.ACVProjects
import ZilberPink.WeilBandJordan
import ZilberPink.WeilBandSpectrum

/-! # The split Weil operator reverses the Jordan weights -/

namespace ZilberPink.Coordinates.WeilBand

open Matrix WeightEstimate SplitLimit Filter
open scoped Topology

noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {B N : Mat r} (D : Chains N) (hr : ∀ σ : ℂ ≃+* ℂ, σ.mapMatrix N = N)

abbrev weil (w : ℤ) (a : Fin r → ℤ) (B : Mat r) := torusOperator w a B Complex.I

theorem weil_mask (hB : B.det ≠ 0) (T : Mat r) :
    mask a B (fun j => factor 0 j) T * weil w a B = weil w a B * T := by
  have he : entries B (weil w a B) = diagonal (fun i => factor w (a i)) := entries_conj hB _
  apply entries_injective hB
  rw [entries_mul hB,entries_mul hB,he]
  ext i j
  rw [mul_diagonal,diagonal_mul,entries_mask hB]
  have hf : factor 0 (a i-a j) * factor w (a j) = factor w (a i) := by
    simp only [factor,mul_mul_mul_comm,← zpow_add₀ Complex.I_ne_zero,← zpow_add₀ (show star Complex.I ≠ 0 by simp),
      sub_add_cancel,show 0-(a i-a j)+(w-a j) = w-a i by omega]
  rw [mul_right_comm,hf]

theorem weil_reverse (h : Relations w a Q B N D.Y) : D.Y * weil w a B = -(weil w a B * D.Y) := by
  have he := congrArg (fun X => weil w a B * X) (h.self D)
  simp only [sharp,mul_neg,← mul_assoc,weil,weil_cancel h.pol.basis,one_mul] at he
  exact neg_eq_iff_eq_neg.mp he

theorem weil_entry (h : Relations w a Q B N D.Y) (s t : D.Index) (he : D.grade s ≠ -D.grade t) :
    D.B.coord s ((weil w a B).mulVec (D.B t)) = 0 := by
  have ht := congrArg (fun X : Mat r => D.B.coord s (X.mulVec (D.B t))) (weil_reverse D h)
  simp only [neg_mulVec,← mulVec_mulVec,D.Y_basis,mulVec_smul,map_neg,map_smul,smul_eq_mul] at ht
  rw [Chains.Y,D.graded_coord,← neg_mul,← Int.cast_neg] at ht
  by_contra hn
  exact he (Int.cast_injective (mul_right_cancel₀ hn ht))

theorem weil_change (h : Relations w a Q B N D.Y) (n : ℕ) :
    (D.change hr n).v * weil w a B = weil w a B * (D.change hr n).l := by
  refine D.matrix_ext fun t => D.coord_ext fun s => ?_
  simp only [← mulVec_mulVec,Chains.change,Chains.dilation,D.graded_basis,D.graded_coord,mulVec_smul,map_smul,smul_eq_mul]
  by_cases he : D.grade s = -D.grade t
  · rw [he,_root_.inv_zpow,_root_.zpow_neg,inv_inv]
  rw [weil_entry D h s t he,mul_zero,mul_zero]

end
end ZilberPink.Coordinates.WeilBand
