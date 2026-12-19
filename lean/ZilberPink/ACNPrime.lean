import ZilberPink.ACNReduction

/-!
# The exceptional geometric sums at levels three and four

For level three the three-term sum is three times
a matrix congruent to the identity modulo three.
At level four the two-term sum has the analogous
property modulo two.
-/

namespace ZilberPink.PrincipalLevel

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {A : Matrix ι ι ℤ}

theorem geom_two_ne (h : AtLevel 4 A) : (geom A 2).det ≠ 0 := by
  obtain ⟨B,rfl⟩ := h.expand
  have he : geom (1 + (4:ℤ) • B) 2 = (2:ℤ) • (1 + (2:ℤ) • B) := by
    simp only [geom,Finset.sum_range_succ,Finset.sum_range_zero,pow_zero,pow_one,zero_add,
      zsmul_eq_mul,Int.cast_ofNat]
    noncomm_ring
  rw [Nat.cast_ofNat,he,Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ (by decide)) (level_add 2 B).det_ne

theorem geom_three_ne (h : AtLevel 3 A) : (geom A 3).det ≠ 0 := by
  obtain ⟨B,rfl⟩ := h.expand
  have he : geom (1 + (3:ℤ) • B) 3 = (3:ℤ) • (1 + (3:ℤ) • (B+B^2)) := by
    simp only [geom,Finset.sum_range_succ,Finset.sum_range_zero,pow_zero,pow_one,zero_add,
      zsmul_eq_mul,Int.cast_ofNat]
    noncomm_ring
  rw [Nat.cast_ofNat,he,Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ (by decide)) (level_add 3 (B+B^2)).det_ne

end

end ZilberPink.PrincipalLevel
