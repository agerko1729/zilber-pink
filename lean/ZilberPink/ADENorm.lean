import ZilberPink.ACVProjects

/-!
# Operator norm of the logarithm in the graded metric
-/

namespace ZilberPink.Coordinates.WeightEstimate.Chains

open Matrix Module

variable {r : ℕ} {N : Mat r} (D : Chains N) {y : ℝ}

theorem normSq_nonneg (hy : 0 ≤ y) (v : Vec r) : 0 ≤ D.normSq y v :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (zpow_nonneg hy _) (sq_nonneg _)

theorem coord_bound (hy : 0 ≤ y) (s : D.Index) (v : Vec r) :
    y^D.grade s * ‖D.B.coord s v‖^2 ≤ D.normSq y v :=
  Finset.single_le_sum (fun t _ => mul_nonneg (zpow_nonneg hy (D.grade t)) (sq_nonneg ‖D.B.coord t v‖)) (Finset.mem_univ s)

theorem normSq_basis (y : ℝ) (s : D.Index) : D.normSq y (D.B s) = y^D.grade s := by
  classical
  rw [normSq,Finset.sum_eq_single_of_mem s (Finset.mem_univ _)]
  · simp [Basis.coord_apply]
  intro t _ ht
  simp [Basis.coord_apply,ht]

theorem coord_first (i : Fin D.k) (v : Vec r) : D.B.coord ⟨i,0⟩ (N.mulVec v) = 0 := by
  rw [← D.dual_coord,mulVec_mulVec,← pow_succ]
  exact D.dual_nil i v

theorem coord_next (i : Fin D.k) (j : Fin (D.l i)) (v : Vec r) :
    D.B.coord ⟨i,j.succ⟩ (N.mulVec v) = D.B.coord ⟨i,j.castSucc⟩ v := by
  rw [← D.dual_coord i j.succ,← D.dual_coord i j.castSucc,mulVec_mulVec,← pow_succ]
  have he : D.l i - j.succ.val + 1 = D.l i - j.castSucc.val := by simp only [Fin.val_succ,Fin.val_castSucc]; omega
  rw [he]

theorem normSq_N (hy : 0 < y) (v : Vec r) :
    y^2 * D.normSq y (N.mulVec v) ≤ Fintype.card D.Index * D.normSq y v := by
  have h (s : D.Index) : y^2 * (y^D.grade s * ‖D.B.coord s (N.mulVec v)‖^2) ≤ D.normSq y v := by
    rcases s with ⟨i,j⟩
    induction j using Fin.cases with
    | zero =>
      simp only [D.coord_first,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero]
      exact D.normSq_nonneg hy.le _
    | succ j =>
      have he : (2:ℤ) + D.grade ⟨i,j.succ⟩ = D.grade ⟨i,j.castSucc⟩ := by simp [grade]; ring
      rw [D.coord_next,← mul_assoc,← zpow_ofNat,← zpow_add₀ hy.ne',he]
      exact D.coord_bound hy.le _ _
  rw [normSq,Finset.mul_sum]
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)

end ZilberPink.Coordinates.WeightEstimate.Chains
