import ZilberPink.WeilTransport

/-!
# The Hodge norm in ordered tensor coordinates

A fixed polarization on the tensor power has the Hodge norm
as its real part on one level and its negative on the next.
-/

namespace ZilberPink.Coordinates.HodgeMinors

open Matrix Plucker
open scoped ComplexOrder MatrixOrder

noncomputable section

abbrev Rows (r k : ℕ) := Fin k → Fin r

variable {r k : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {B : Mat r}

def level (a : Fin r → ℤ) (s : Rows r k) : ℤ := ∑ j, a (s j)

def twist (w : ℤ) (k : ℕ) (L : ℤ) : ℂ := Complex.I ^ (2 * L - (k:ℤ) * w)

theorem twist_pred (w : ℤ) (k : ℕ) (L : ℤ) : twist w k (L-1) = -twist w k L := by
  unfold twist
  rw [show 2*(L-1)-(k:ℤ)*w = (2*L-(k:ℤ)*w)-2 by ring,zpow_sub₀ Complex.I_ne_zero]
  rw [zpow_two,Complex.I_mul_I,div_neg,div_one]

theorem power_adjoint (k : ℕ) (A : Mat r) : power k A.conjTranspose = (power k A).conjTranspose := by
  ext i j
  simp [power,conjTranspose_apply]

theorem power_unit (k : ℕ) {A : Mat r} (hA : IsUnit A) : IsUnit (power k A) := by
  let f : Mat r →* Matrix (Rows r k) (Rows r k) ℂ :=
    { toFun := power k, map_mul' := power_mul k, map_one' := power_one k }
  exact hA.map f

theorem power_pos (k : ℕ) {A : Mat r} (hA : A.PosDef) : (power k A).PosDef := by
  obtain ⟨L,hL,rfl⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp hA.isStrictlyPositive
  rw [Matrix.star_eq_conjTranspose,power_mul,power_adjoint]
  exact Matrix.PosDef.conjTranspose_mul_self _ (mulVec_injective_of_isUnit (power_unit k hL))

private theorem twist_eq_prod (a : Fin r → ℤ) (w : ℤ) (s : Rows r k) :
    (∏ j, Complex.I ^ (2*a (s j)-w)) = twist w k (level a s) := by
  have h (S : Finset (Fin k)) : (∏ j ∈ S, Complex.I ^ (2*a (s j)-w)) =
      Complex.I ^ (∑ j ∈ S, (2*a (s j)-w)) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert j S hj ih => rw [Finset.prod_insert hj,Finset.sum_insert hj,zpow_add₀ Complex.I_ne_zero,ih]
  simp [h,twist,level,Finset.sum_sub_distrib,Finset.mul_sum]

theorem power_weil (hB : Polarized w a Q B) (k : ℕ) :
    power k (torusOperator w a B Complex.I) * power k B =
      power k B * diagonal (fun s => twist w k (level a s)) := by
  rw [← power_mul]
  have hh (i j : Fin r) : (torusOperator w a B Complex.I * B) i j =
      B i j * Complex.I ^ (2*a j - w) := by
    have he := congrFun (weil_piece hB (column_in_piece a B j)) i
    exact he.trans (mul_comm _ _)
  ext s t
  rw [mul_diagonal]
  simp only [power,hh,Finset.prod_mul_distrib,twist_eq_prod]

/-- Squared length for the polarization with phase fixed by the
first index L of the selected determinant line. -/
def value (w : ℤ) (Q : Matrix (Fin r) (Fin r) ℚ) (L : ℤ) (v : Rows r k → ℂ) : ℝ :=
  (twist w k L * dotProduct (star v) ((power k (Q.map (algebraMap ℚ ℂ)).transpose).mulVec v)).re

theorem value_smul (w : ℤ) (Q : Matrix (Fin r) (Fin r) ℚ) (L : ℤ) (c : ℂ) (v : Rows r k → ℂ) :
    value w Q L (c • v) = ‖c‖^2 * value w Q L v := by
  unfold value
  rw [star_smul,mulVec_smul,smul_dotProduct,dotProduct_smul]
  simp only [smul_eq_mul]
  rw [← mul_assoc (star c),Complex.star_def,Complex.conj_mul',mul_left_comm]
  simp [← Complex.ofReal_pow]

theorem value_pred (w : ℤ) (Q : Matrix (Fin r) (Fin r) ℚ) (L : ℤ) (v : Rows r k → ℂ) :
    value w Q (L-1) v = -value w Q L v := by
  simp only [value,twist_pred,neg_mul,Complex.neg_re]

def OnLevel (a : Fin r → ℤ) (L : ℤ) (v : Rows r k → ℂ) : Prop :=
  ∀ s, level a s ≠ L → v s = 0

theorem value_eq (hB : Polarized w a Q B) {L : ℤ} {v : Rows r k → ℂ} (hv : OnLevel a L v) :
    value w Q L ((power k B).mulVec v) =
      MetricCompact.quadratic (power k (weilForm w a Q B)) ((power k B).mulVec v) := by
  have he : (diagonal (fun s => twist w k (level a s))).mulVec v = twist w k L • v := by
    ext s
    rw [mulVec_diagonal]
    by_cases h : level a s = L
    · simp [h]
    simp [hv s h]
  have hh : (power k (torusOperator w a B Complex.I)).mulVec ((power k B).mulVec v) =
      twist w k L • (power k B).mulVec v := by
    rw [mulVec_mulVec,power_weil hB,← mulVec_mulVec,he,mulVec_smul]
  unfold value MetricCompact.quadratic weilForm
  rw [power_mul,← mulVec_mulVec,hh,mulVec_smul,dotProduct_smul,smul_eq_mul]

theorem value_pos (hB : Polarized w a Q B) {L : ℤ} {v : Rows r k → ℂ} (hv : OnLevel a L v)
    (hne : v ≠ 0) : 0 < value w Q L ((power k B).mulVec v) := by
  rw [value_eq hB hv]
  have hu := power_unit k ((isUnit_iff_isUnit_det B).mpr (isUnit_iff_ne_zero.mpr hB.basis))
  have hn : (power k B).mulVec v ≠ 0 :=
    fun he => hne (mulVec_injective_of_isUnit hu (he.trans (mulVec_zero _).symm))
  exact ((power_pos k (weil_posDef hB)).dotProduct_mulVec_pos hn).1

end
end ZilberPink.Coordinates.HodgeMinors
