import ZilberPink.DetectorPairing

/-!
# The positive definite Weil form

In a fixed marking let C be the action of the imaginary unit. The
matrix of the Hermitian form is Qᵀ C with the first vector conjugated.
On the Hodge summand with first index p the operator C acts by
i^(2p-w). Orthogonality removes the cross terms between different
indices, so the positivity condition on the summands suffices.
-/

namespace ZilberPink.Coordinates

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {B : Mat r}
  {Q : Matrix (Fin r) (Fin r) ℚ}

/-- The component of a vector in the columns with first Hodge index p. -/
noncomputable def hodgeComponent (a : Fin r → ℤ) (B : Mat r) (v : Vec r) (p : ℤ) : Vec r :=
  B.mulVec (fun j => if a j = p then B⁻¹.mulVec v j else 0)

theorem hodgeComponent_mem (a : Fin r → ℤ) (B : Mat r) (v : Vec r) (p : ℤ) :
    hodgeComponent a B v p ∈ piece a B p :=
  ⟨_, fun _ hj => if_neg hj, rfl⟩

theorem sum_hodgeComponent (a : Fin r → ℤ) (hB : B.det ≠ 0) (v : Vec r) :
    ∑ p ∈ Finset.univ.image a, hodgeComponent a B v p = v := by
  unfold hodgeComponent
  rw [← Matrix.mulVec_sum]
  have he : (∑ p ∈ Finset.univ.image a, fun j => if a j = p then B⁻¹.mulVec v j else 0) =
      B⁻¹.mulVec v := by
    funext j
    have hj : a j ∈ Finset.univ.image a := Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
    simp [Finset.sum_apply, hj]
  rw [he, Matrix.mulVec_mulVec, B.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hB), Matrix.one_mulVec]

theorem weil_piece (hB : Polarized w a Q B) {p : ℤ} {v : Vec r} (hv : v ∈ piece a B p) :
    (torusOperator w a B Complex.I).mulVec v = Complex.I ^ (2 * p - w) • v := by
  let s : ℤ → ℂ := fun p => Complex.I ^ p * (star Complex.I) ^ (w - p)
  have ht := (torusOperator_iff w a B hB.basis Complex.I _).mp rfl
  simp only [mul_assoc] at ht
  rw [(column_action_iff a B _ s).mp ht p v hv]
  have hi : star Complex.I = Complex.I⁻¹ := by simp
  unfold s
  rw [hi, inv_zpow, ← zpow_neg, ← zpow_add₀ Complex.I_ne_zero,
    show p + -(w - p) = 2 * p - w by omega]

/-- In the Hermitian form, distinct first indices are orthogonal. -/
theorem weil_metric_formula (hB : Polarized w a Q B) (u v : Vec r) :
    dotProduct (star u)
        (((Q.map (algebraMap ℚ ℂ)).transpose * torusOperator w a B Complex.I).mulVec v) =
      ∑ p ∈ Finset.univ.image a, Complex.I ^ (2 * p - w) *
        pairing Q (hodgeComponent a B v p) (star (hodgeComponent a B u p)) := by
  let M := (Q.map (algebraMap ℚ ℂ)).transpose * torusOperator w a B Complex.I
  let P := Finset.univ.image a
  have ht (p q : ℤ) : dotProduct (star (hodgeComponent a B u q)) (M.mulVec (hodgeComponent a B v p)) =
      Complex.I ^ (2 * p - w) * pairing Q (hodgeComponent a B v p) (star (hodgeComponent a B u q)) := by
    unfold M
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec,
      weil_piece hB (hodgeComponent_mem a B v p), smul_dotProduct, smul_eq_mul, pairing_eq_dotProduct]
  calc
    _ = dotProduct (star (∑ q ∈ P, hodgeComponent a B u q))
        (M.mulVec (∑ p ∈ P, hodgeComponent a B v p)) := by
      rw [sum_hodgeComponent a hB.basis, sum_hodgeComponent a hB.basis]
    _ = _ := by
      rw [star_sum, Matrix.mulVec_sum, dotProduct_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [sum_dotProduct, Finset.sum_eq_single_of_mem p hp]
      · exact ht p p
      · intro q _ hqp
        rw [ht, hB.orthogonal _ _ _ _ (hodgeComponent_mem a B v p)
          (hB.realForm _ _ (hodgeComponent_mem a B u q)) (by omega), mul_zero]

private theorem pairing_swap (hB : Polarized w a Q B) (v u : Vec r) :
    pairing Q v u = (-1 : ℂ) ^ w * pairing Q u v := by
  unfold pairing
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hB.parity j i]
  push_cast
  ac_rfl

private theorem pairing_star (v u : Vec r) :
    star (pairing Q v u) = pairing Q (star v) (star u) := by
  simp only [pairing, star_sum, star_mul', star_ratCast, Pi.star_apply]

private theorem weil_term_star (hB : Polarized w a Q B) (p : ℤ) (u v : Vec r) :
    star (Complex.I ^ (2 * p - w) * pairing Q v (star u)) =
      Complex.I ^ (2 * p - w) * pairing Q u (star v) := by
  have hs : (-1 : ℂ) ^ (2 * p - w) * (-1 : ℂ) ^ w = 1 := by
    rw [← zpow_add₀ (by simp), sub_add_cancel, zpow_mul, zpow_two, neg_mul_neg, one_mul, one_zpow]
  have he : star (Complex.I ^ (2 * p - w)) * (-1 : ℂ) ^ w = Complex.I ^ (2 * p - w) := by
    rw [star_zpow₀, Complex.star_def, Complex.conj_I, ← neg_one_mul Complex.I,
      mul_zpow, mul_right_comm, hs, one_mul]
  rw [star_mul', pairing_star, star_star, pairing_swap hB, ← mul_assoc, he]

open scoped ComplexOrder

/-- The positivity of the Weil form follows from the polarization axioms. -/
theorem weil_posDef (hB : Polarized w a Q B) :
    ((Q.map (algebraMap ℚ ℂ)).transpose * torusOperator w a B Complex.I).PosDef := by
  let M := (Q.map (algebraMap ℚ ℂ)).transpose * torusOperator w a B Complex.I
  have hs (u v : Vec r) :
      star (dotProduct (star u) (M.mulVec v)) = dotProduct (star v) (M.mulVec u) := by
    unfold M
    rw [weil_metric_formula hB, weil_metric_formula hB, star_sum]
    exact Finset.sum_congr rfl fun p _ => weil_term_star hB p _ _
  change M.PosDef
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.IsHermitian.ext ?_) ?_
  · intro i j
    simpa only [Pi.star_single, star_one, Matrix.mulVec_single_one, single_one_dotProduct,
      Matrix.col_apply] using hs (Pi.single j 1) (Pi.single i 1)
  intro v hv
  refine Complex.pos_iff.mpr ⟨?_, (Complex.conj_eq_iff_im.mp (hs v v)).symm⟩
  obtain ⟨p, hp, hne⟩ : ∃ p ∈ Finset.univ.image a, hodgeComponent a B v p ≠ 0 := by
    by_contra! he
    exact hv ((sum_hodgeComponent a hB.basis v).symm.trans (Finset.sum_eq_zero he))
  unfold M
  rw [weil_metric_formula hB, Complex.re_sum]
  refine Finset.sum_pos' ?_ ⟨p, hp, hB.positive p _ (hodgeComponent_mem a B v p) hne⟩
  intro q _
  by_cases hz : hodgeComponent a B v q = 0
  · simp [hz, pairing]
  · exact (hB.positive q _ (hodgeComponent_mem a B v q) hz).le

end ZilberPink.Coordinates
