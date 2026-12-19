import ZilberPink.MTDirectProjection

/-!
# Restriction to summands in a joint representation

Off-block entries vanish on the torus of a list of pure
structures. Each block uses its own Hodge filtration.
-/

namespace ZilberPink.Coordinates.HodgeSum

variable {r s : ℕ}

def firstMat (T : Mat (r + s)) : Mat r := T.submatrix (Fin.castAdd s) (Fin.castAdd s)

def secondMat (T : Mat (r + s)) : Mat s := T.submatrix (Fin.natAdd r) (Fin.natAdd r)

@[simp] theorem firstMat_block (A : Mat r) (B : Mat s) : firstMat (block A B) = A :=
  by ext i j; exact block_ll _ _ i j

@[simp] theorem secondMat_block (A : Mat r) (B : Mat s) : secondMat (block A B) = B :=
  by ext i j; exact block_rr _ _ i j

theorem block_of_zero {T : Mat (r + s)}
    (h : ∀ i j, T (Fin.castAdd s i) (Fin.natAdd r j) = 0)
    (k : ∀ i j, T (Fin.natAdd r i) (Fin.castAdd s j) = 0) :
    block (firstMat T) (secondMat T) = T := by
  ext i j
  induction i using Fin.addCases <;> induction j using Fin.addCases
  · exact block_ll _ _ _ _
  · exact (block_lr _ _ _ _).trans (h _ _).symm
  · exact (block_rl _ _ _ _).trans (k _ _).symm
  · exact block_rr _ _ _ _

theorem block_inv {A : Mat r} {B : Mat s} (hA : A.det ≠ 0) (hB : B.det ≠ 0) :
    (block A B)⁻¹ = block A⁻¹ B⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [block_mul, A.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hA),
    B.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hB), block_one]

theorem block_sub (A C : Mat r) (B D : Mat s) :
    block A B - block C D = block (A - C) (B - D) := by
  ext i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp

theorem block_mem_parabolic (a : Fin r → ℤ) (b : Fin s → ℤ)
    (A C : Mat r) (B D : Mat s) :
    block C D ∈ parabolic (Fin.append a b) (block A B) ↔ C ∈ parabolic a A ∧ D ∈ parabolic b B := by
  constructor
  · intro h
    constructor
    · intro p v hv
      have hu : Fin.append v 0 ∈ step (Fin.append a b) (block A B) p := by
        rw [mem_step, left_append, right_append]
        exact ⟨hv, 0, fun _ _ => rfl, Matrix.mulVec_zero B⟩
      have hm := (mem_step A B _ a b p).mp (h p _ hu)
      simpa using hm.1
    · intro p v hv
      have hu : Fin.append 0 v ∈ step (Fin.append a b) (block A B) p := by
        rw [mem_step, left_append, right_append]
        exact ⟨⟨0, fun _ _ => rfl, Matrix.mulVec_zero A⟩, hv⟩
      have hm := (mem_step A B _ a b p).mp (h p _ hu)
      simpa using hm.2
  · rintro ⟨h, k⟩ p v hv
    rw [mem_step] at hv ⊢
    rw [left_mulVec, right_mulVec]
    exact ⟨h p _ hv.1, k p _ hv.2⟩

end ZilberPink.Coordinates.HodgeSum
