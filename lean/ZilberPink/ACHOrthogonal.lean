import ZilberPink.ACHPower

/-!
# Orthogonal Hodge levels in tensor coordinates
-/

namespace ZilberPink.Coordinates.HodgeMinors

open Matrix Plucker

noncomputable section

variable {r k : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {B : Mat r}

private theorem inner_zero (hB : Polarized w a Q B) {i j : Fin r} (h : a i ≠ a j) :
    (B.conjTranspose * (Q.map (algebraMap ℚ ℂ)).transpose * B) i j = 0 := by
  have hh := hB.orthogonal _ _ _ _ (column_in_piece a B j)
    (hB.realForm _ _ (column_in_piece a B i)) (by omega)
  rw [pairing_eq_dotProduct,← dotProduct_transpose_mulVec] at hh
  rw [mul_assoc]
  exact hh

private theorem inner_tensor_zero (hB : Polarized w a Q B) {s t : Rows r k} (h : level a s ≠ level a t) :
    power k (B.conjTranspose * (Q.map (algebraMap ℚ ℂ)).transpose * B) s t = 0 := by
  obtain ⟨i,hi⟩ : ∃ i, a (s i) ≠ a (t i) := by
    by_contra! he
    exact h (Finset.sum_congr rfl fun i _ => he i)
  exact Finset.prod_eq_zero (Finset.mem_univ i) (inner_zero hB hi)

private theorem orthogonal (hB : Polarized w a Q B) {u v : Rows r k → ℂ}
    (huv : ∀ s t, u s ≠ 0 → v t ≠ 0 → level a s ≠ level a t) :
    dotProduct (star ((power k B).mulVec u))
      ((power k (Q.map (algebraMap ℚ ℂ)).transpose).mulVec ((power k B).mulVec v)) = 0 := by
  rw [star_mulVec,← dotProduct_mulVec,mulVec_mulVec,mulVec_mulVec,← power_adjoint,← power_mul,← power_mul]
  apply Finset.sum_eq_zero
  intro s _
  by_cases hu : u s = 0
  · simp [hu]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun t _ => ?_)
  by_cases hv : v t = 0
  · simp [hv]
  exact mul_eq_zero_of_left (inner_tensor_zero hB (huv s t hu hv)) _

theorem value_add (hB : Polarized w a Q B) {L : ℤ} {u v : Rows r k → ℂ}
    (hu : OnLevel a L u) (hv : ∀ s, level a s = L → v s = 0) :
    value w Q L ((power k B).mulVec (u + v)) =
      value w Q L ((power k B).mulVec u) + value w Q L ((power k B).mulVec v) := by
  have hh (s t) (hs : u s ≠ 0) (ht : v t ≠ 0) : level a s ≠ level a t := by
    by_contra h
    exact ht (hv t (h.symm.trans (not_ne_iff.mp (mt (hu s) hs))))
  have h₁ := orthogonal hB hh
  have h₂ := orthogonal hB (u := v) (v := u) fun s t hs ht => (hh t s ht hs).symm
  simp only [value,mulVec_add,star_add,add_dotProduct,dotProduct_add,h₁,h₂,zero_add,add_zero,mul_add,
    Complex.add_re]

theorem continuous_value (w : ℤ) (Q : Matrix (Fin r) (Fin r) ℚ) (L : ℤ) :
    Continuous (value (k := k) w Q L) := by
  unfold value dotProduct mulVec
  fun_prop

end
end ZilberPink.Coordinates.HodgeMinors
