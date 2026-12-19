import ZilberPink.FMForm

/-!
# Polarized filtration projections

The two summands of a vector in opposite filtration steps
are orthogonal for the polarization paired with conjugation.
-/

namespace ZilberPink.Coordinates.FixedPart

open Matrix SplitAnalytic FiniteMonodromy

variable {r : ℕ} {w p : ℤ} {a : Fin r → ℤ} {B C : Mat r}
    {Q : Matrix (Fin r) (Fin r) ℚ} {u v : Vec r}

theorem projection_mem (a : Fin r → ℤ) (B : Mat r) (p : ℤ) (v : Vec r) :
    (projector a B p).mulVec v ∈ step a B p := by
  rw [projector, op, ← mulVec_mulVec, ← mulVec_mulVec]
  refine ⟨_, ?_, rfl⟩
  intro i hi
  rw [mulVec_diagonal, above, if_neg (show ¬ p ≤ a i from hi), zero_mul]

theorem component_eq (a : Fin r → ℤ) (B : Mat r) (v : Vec r) (p : ℤ) :
    hodgeComponent a B v p = (projector a B p).mulVec v - (projector a B (p + 1)).mulVec v := by
  simp only [projector, op, ← mulVec_mulVec, ← mulVec_sub, hodgeComponent]
  apply congrArg B.mulVec
  funext i
  simp only [Pi.sub_apply, mulVec_diagonal, above]
  split_ifs <;> first | omega | simp

theorem project_piece (hd : B.det ≠ 0) {q : ℤ} (hv : v ∈ piece a B q) (p : ℤ) :
    (projector a B p).mulVec v = above p q • v :=
  (column_action_iff a B (projector a B p) (above p)).mp (op_columns a B hd (above p)) q v hv

theorem proj_eq (hd : B.det ≠ 0) (hc : C.det ≠ 0)
    (he : ∀ q, piece a B q = piece a C q) (p : ℤ) (v : Vec r) :
    (projector a B p).mulVec v = (projector a C p).mulVec v := by
  rw [← sum_hodgeComponent a hd v, mulVec_sum, mulVec_sum]
  apply Finset.sum_congr rfl
  intro q _
  have hv := hodgeComponent_mem a B v q
  rw [project_piece hd hv, project_piece hc ((he q).subset hv)]

theorem projection_complement (hB : Polarized w a Q B) (p : ℤ) (v : Vec r) :
    (projector a B p).mulVec v + star ((projector a B (w + 1 - p)).mulVec (star v)) = v := by
  rw [← sum_hodgeComponent a hB.basis v, mulVec_sum, star_sum, mulVec_sum, star_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q _
  have h := hodgeComponent_mem a B v q
  rw [project_piece hB.basis h, project_piece hB.basis (hB.realForm _ _ h)]
  by_cases he : p ≤ q
  · rw [above, above, if_pos he, if_neg (by omega : ¬ w + 1 - p ≤ w - q)]
    simp
  rw [above, above, if_neg he, if_pos (by omega : w + 1 - p ≤ w - q)]
  simp

theorem projection_residual (hd : B.det ≠ 0) (a : Fin r → ℤ) (p : ℤ) (v : Vec r) :
    v - (projector a B p).mulVec v ∈ columnSpace B {i | a i < p} := by
  apply (mem_columns hd _ _).mpr
  intro i hi
  rw [mulVec_sub, Pi.sub_apply, projector, op, ← mulVec_mulVec, ← mulVec_mulVec,
    mulVec_mulVec, B.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hd), one_mulVec, mulVec_diagonal,
    above, if_pos (show p ≤ a i from le_of_not_gt hi), one_mul, sub_self]

theorem opposite_orthogonal (hB : Polarized w a Q B) (hv : v ∈ step a B p)
    (hu : u ∈ columnSpace B {i | a i < p}) :
    pairing Q u (star v) = 0 ∧ pairing Q v (star u) = 0 := by
  have h (q : ℤ) : pairing Q u (star (hodgeComponent a B v q)) = 0 ∧
      pairing Q (hodgeComponent a B v q) (star u) = 0 := by
    by_cases hq : p ≤ q
    · exact orthogonal_of_absent hB (hodgeComponent_mem ..) fun j hj =>
        (mem_columns hB.basis _ _).mp hu j (by change ¬ a j < p; omega)
    have he : hodgeComponent a B v q = 0 := by
      unfold hodgeComponent
      rw [show (fun j => if a j = q then B⁻¹.mulVec v j else 0) = 0 by
        funext j
        split_ifs with hj
        · exact (mem_columns hB.basis _ _).mp hv j (by change ¬ p ≤ a j; omega)
        · rfl, mulVec_zero]
    simp [he, pairing]
  rw [← sum_hodgeComponent a hB.basis v, pairing_eq_dotProduct, pairing_eq_dotProduct,
    sum_dotProduct, star_sum, mulVec_sum, dotProduct_sum]
  simp only [← pairing_eq_dotProduct]
  exact ⟨Finset.sum_eq_zero fun q _ => (h q).1, Finset.sum_eq_zero fun q _ => (h q).2⟩

end ZilberPink.Coordinates.FixedPart
