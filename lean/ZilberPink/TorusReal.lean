import ZilberPink.TorusCircle

/-!
# Reality and continuity of the Hodge torus operators

Conjugation exchanges the two indices of a Hodge summand. It also
exchanges the exponents in the character on that summand. Thus each
torus operator has real entries in the given marking.
-/

namespace ZilberPink.Coordinates

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {B : Mat r}
  {Q : Matrix (Fin r) (Fin r) ℚ}

theorem torusOperator_conj (hB : Polarized w a Q B) (z : ℂ) :
    (torusOperator w a B z).map (starRingEnd ℂ) = torusOperator w a B z := by
  let s : ℤ → ℂ := fun p => z ^ p * (star z) ^ (w - p)
  let T := torusOperator w a B z
  have he (p) : star (s (w - p)) = s p := by
    simp only [s, sub_sub_cancel, star_mul, star_zpow₀, star_star]
  have ht := (torusOperator_iff w a B hB.basis z T).mp rfl
  apply (torusOperator_iff w a B hB.basis z _).mpr
  simp only [mul_assoc] at ht ⊢
  apply (column_action_iff a B _ s).mpr
  intro p v hv
  have hs := (column_action_iff a B T s).mp ht (w - p) (star v) (hB.realForm p v hv)
  have hc : star (T.mulVec (star v)) = (T.map (starRingEnd ℂ)).mulVec (star (star v)) :=
    funext fun i => (starRingEnd ℂ).map_mulVec T (star v) i
  rw [hs, star_smul, he, star_star] at hc
  exact hc.symm

theorem torusOperator_one (w : ℤ) (a : Fin r → ℤ) (B : Mat r) (hB : B.det ≠ 0) :
    torusOperator w a B 1 = 1 := by
  simpa using torusOperator_real w a B hB 1 one_ne_zero

/-- Entrywise continuity in the torus parameter on any set avoiding zero. -/
theorem torusOperator_continuousOn (w : ℤ) (a : Fin r → ℤ) (B : Mat r)
    {S : Set ℂ} (hS : ∀ z ∈ S, z ≠ 0) (i j : Fin r) :
    ContinuousOn (fun z => torusOperator w a B z i j) S := by
  have hc (p : ℤ) : ContinuousOn (fun z : ℂ => z ^ p * (star z) ^ (w - p)) S :=
    (continuousOn_id.zpow₀ p (fun z hz => Or.inl (hS z hz))).mul
      (continuous_star.continuousOn.zpow₀ (w - p) (fun z hz => Or.inl (star_ne_zero.mpr (hS z hz))))
  simp only [torusOperator, Matrix.mul_apply, Matrix.diagonal_apply]
  apply continuousOn_finsetSum
  intro k _
  apply ContinuousOn.mul _ continuousOn_const
  apply continuousOn_finsetSum
  intro l _
  apply ContinuousOn.mul continuousOn_const
  split
  · exact hc _
  · exact continuousOn_const

end ZilberPink.Coordinates
