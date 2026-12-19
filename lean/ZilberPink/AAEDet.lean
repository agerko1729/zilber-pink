import ZilberPink.ZLClear

/-!
# Bounds for determinants of growing size

Expansion on one row at a time gives a polynomial dependence
on the matrix size when a common denominator is known.
-/

namespace ZilberPink.Separation

open MvPolynomial Precision

variable {n k N B : ℕ} {L : CoeffField}

theorem ClearPoly.neg {p : MvPolynomial (Fin n) ℂ} (h : ClearPoly L N B p) : ClearPoly L N B (-p) := by
  intro e
  obtain ⟨x,he,hi,hx⟩ := h e
  rw [coeff_neg,← he]
  exact ⟨-x,rfl,by rw [mul_neg]; exact hi.neg,by simpa using hx⟩

def minorCost (n B k : ℕ) := k * (B + (B+1)^n + k)

theorem ClearPoly.determinant (A : Matrix (Fin k) (Fin k) (MvPolynomial (Fin n) ℂ))
    (h : ∀ i j, (A i j).totalDegree ≤ B ∧ ClearPoly L N B (A i j)) :
    A.det.totalDegree ≤ k*B ∧ ClearPoly L (N^k) (minorCost n B k) A.det := by
  classical
  induction k with
  | zero =>
    rw [Matrix.det_isEmpty,pow_zero]
    refine ⟨by simp,fun e => ?_⟩
    rw [coeff_one]
    split
    · exact (Clear.one L).mono (Nat.zero_le _)
    · exact Clear.zero ..
  | succ k ih =>
    have ht (j : Fin (k+1)) :
        let p := (-1)^j.val * A 0 j * (A.submatrix Fin.succ j.succAbove).det
        p.totalDegree ≤ (k+1)*B ∧ ClearPoly L (N^(k+1)) (B + minorCost n B k + (B+1)^n) p := by
      let D := A.submatrix Fin.succ j.succAbove
      obtain ⟨hd,hc⟩ := ih D (fun i l => h _ _)
      have hb : (A 0 j).support.card ≤ (B+1)^n := by
        refine (support_card_bound _).trans ?_
        rw [Fintype.card_fin]
        exact Nat.pow_le_pow_left (Nat.succ_le_succ (h 0 j).1) n
      have hdeg : (A 0 j * D.det).totalDegree ≤ (k+1)*B := by
        rw [Nat.succ_mul,add_comm (k * B)]
        exact (totalDegree_mul _ _).trans (Nat.add_le_add (h 0 j).1 hd)
      have hclear : ClearPoly L (N^(k+1)) (B + minorCost n B k + (B+1)^n) (A 0 j * D.det) := by
        rw [pow_succ']
        exact ((h 0 j).2.mul hc).mono (Nat.add_le_add_left hb _)
      rcases neg_one_pow_eq_or (MvPolynomial (Fin n) ℂ) j.val with he | he
      · simpa only [he,one_mul] using And.intro hdeg hclear
      simpa only [he,neg_one_mul,neg_mul,one_mul,totalDegree_neg] using And.intro hdeg hclear.neg
    rw [Matrix.det_succ_row_zero]
    refine ⟨totalDegree_finsetSum_le (fun j _ => (ht j).1),
      (ClearPoly.sum Finset.univ (fun j _ => (ht j).2)).mono ?_⟩
    rw [Finset.card_univ,Fintype.card_fin]
    unfold minorCost
    nlinarith

end ZilberPink.Separation
