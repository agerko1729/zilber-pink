import ZilberPink.HodgeResidueNilMorph

/-! The normalized logarithmic flow respects every rectangular intertwiner. -/

namespace ZilberPink.Coordinates.HodgeMinors.Residue

open Matrix NormedSpace

variable {d r : ℕ} {T : Mat d} {U : Mat r} {A : Matrix (Fin d) (Fin r) ℂ}
    (D : Data T) (E : Data U)

theorem Data.exp_injective {i : Fin D.m} {j : Fin E.m}
    (h : Complex.exp (D.eigen i) = Complex.exp (E.eigen j)) : D.eigen i = E.eigen j := by
  let b := turn / (↑(D.m*E.m):ℂ)
  have hl : D.eigen i = (↑(i.val*E.m):ℂ)*b := by
    unfold Data.eigen b
    push_cast
    field_simp [D.m_ne,E.m_ne]
  have hr : E.eigen j = (↑(D.m*j.val):ℂ)*b := by
    unfold Data.eigen b
    push_cast
    field_simp [D.m_ne,E.m_ne]
  rw [hl,hr,Complex.exp_nat_mul,Complex.exp_nat_mul] at h
  have eq := (primitive (Nat.mul_pos D.pos E.pos)).pow_inj
    (Nat.mul_lt_mul_of_pos_right i.isLt E.pos) (Nat.mul_lt_mul_of_pos_left j.isLt D.pos) h
  rw [hl,hr,eq]

theorem Data.eigen_of_block (h : T * A = A * U) {i : Fin D.m} {j : Fin E.m}
    (hn : projection D.S i * A * projection E.S j ≠ 0) : D.eigen i = E.eigen j := by
  apply D.exp_injective E
  apply smul_left_injective ℂ hn
  change _ • (projection D.S i * A * projection E.S j) = _ • (projection D.S i * A * projection E.S j)
  rw [D.exp_eigen,E.exp_eigen,← Matrix.smul_mul,← Matrix.smul_mul,← mul_projection D.pos D.S_pow,
    (commute_projection (Commute.refl D.S) i).eq,Matrix.mul_assoc (projection D.S i) D.S,
    D.intertwine_S E h,← Matrix.mul_assoc (projection D.S i),Matrix.mul_assoc _ E.S,
    mul_projection E.pos E.S_pow,Matrix.mul_smul]

theorem Data.intertwine_parts (h : T * A = A * U) (f : ℂ → ℂ) :
    (∑ i : Fin D.m, f (D.eigen i) • projection D.S i) * A =
      A * (∑ j : Fin E.m, f (E.eigen j) • projection E.S j) := by
  let P := fun i : Fin D.m => projection D.S i
  let Q := fun j : Fin E.m => projection E.S j
  have he (i : Fin D.m) (j : Fin E.m) :
      (f (D.eigen i) • P i) * A * Q j = P i * (A * (f (E.eigen j) • Q j)) := by
    rw [Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_smul,← Matrix.mul_assoc]
    by_cases hz : P i * A * Q j = 0
    · simp only [hz,smul_zero]
    rw [D.eigen_of_block E h hz]
  calc
    _ = ∑ i, ∑ j, (f (D.eigen i) • P i) * A * Q j := by
      simp only [← Matrix.mul_sum,Q,sum_projection E.S E.pos,Matrix.mul_one,P,← Matrix.sum_mul]
    _ = ∑ j, ∑ i, P i * (A * (f (E.eigen j) • Q j)) := by simp_rw [he]; rw [Finset.sum_comm]
    _ = _ := by simp only [← Matrix.sum_mul,P,sum_projection D.S D.pos,Matrix.one_mul,Q,← Matrix.mul_sum]

theorem Data.intertwine_phase (h : T * A = A * U) (z : ℂ) : phase D.L z * A = A * phase E.L z := by
  have he : phase D.part z * A = A * phase E.part z := by
    rw [D.phase_part,E.phase_part]
    exact D.intertwine_parts E h (fun v => Complex.exp (z*v))
  rw [D.phase_L,E.phase_L,Matrix.mul_assoc,D.intertwine_N E h,← Matrix.mul_assoc,he,Matrix.mul_assoc]

end ZilberPink.Coordinates.HodgeMinors.Residue
