import ZilberPink.AdjointMotionChains

/-! Power traces as sums of powers of the diagonal entries, with repetitions. -/

namespace ZilberPink.AdjointMotion

open Set Function Matrix Coordinates Module
noncomputable section

namespace Frame

variable {r : ℕ} {A : Mat r} (F : Frame A)

def reduced (n : ℕ) : Mat r := F.B⁻¹ * A^n * F.B

theorem reduced_zero : F.reduced 0 = 1 := by
  rw [reduced,pow_zero,mul_one,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr F.det)]

theorem reduced_step (j : Fin r) :
    (∀ n i, F.reduced (n+1) i j = F.diag j * F.reduced n i j) ∨
    ∃ l, F.level l < F.level j ∧ ∀ n i,
      F.reduced (n+1) i j = F.diag j * F.reduced n i j + F.reduced n i l := by
  have h (n) : (F.reduced (n+1)).col j = (F.B⁻¹*A^n).mulVec (A.mulVec (F.B.col j)) := by
    rw [reduced,pow_succ,←mul_assoc,mulVec_mulVec]
    rfl
  rcases F.chain j with he|⟨l,hl,he⟩
  · left
    intro n i
    have hh := h n
    rw [he,mulVec_smul] at hh
    exact congrFun hh i
  right
  refine ⟨l,hl,fun n i => ?_⟩
  have hh := h n
  rw [he,mulVec_add,mulVec_smul] at hh
  exact congrFun hh i

theorem reduced_entry (n : ℕ) (i j : Fin r) (h : F.level j ≤ F.level i) :
    F.reduced n i j = if i = j then F.diag j ^ n else 0 := by
  induction n generalizing j with
  | zero => rw [F.reduced_zero,Matrix.one_apply,pow_zero]
  | succ n ih =>
    have he : F.reduced (n+1) i j = F.diag j * F.reduced n i j := by
      rcases F.reduced_step j with he|⟨l,hl,he⟩
      · exact he n i
      have hi : i ≠ l := fun e => (hl.trans_le h).ne (congrArg _ e.symm)
      rw [he,ih l (hl.le.trans h),if_neg hi,add_zero]
    rw [he,ih j h,pow_succ']
    split_ifs <;> simp

theorem power_trace (n : ℕ) : (A^n).trace = ∑ i, F.diag i ^ n := by
  have h : (F.reduced n).trace = (A^n).trace := by
    rw [reduced,trace_mul_comm,←mul_assoc,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr F.det),one_mul]
  rw [←h]
  exact Finset.sum_congr rfl fun i _ => (F.reduced_entry n i i le_rfl).trans (if_pos rfl)

end Frame

end
end ZilberPink.AdjointMotion
