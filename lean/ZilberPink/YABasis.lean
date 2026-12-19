import ZilberPink.Trace

/-!
# The basis matrix for normalized pointed systems

Rebasing and substitution are compatible on the nose provided the
change of basis fixes the marked column.
-/

namespace ZilberPink.Trace
open Matrix
noncomputable section

variable {F D T R : Type*} [Group F] [Fintype D] [DecidableEq D] [Fintype T] [CommRing R]
  {e : D} {w : T → F} {b : D → T → R}

/-- The columns obtained by evaluating the basis words after substitution. -/
def basisMatrix (e : D) (w : T → F) (b : D → T → R) (X : Pointed F D R) (α : F →* F) :
    Matrix D D R := fun i j => (∑ a, b j a • X.P (α (w a))) i e

theorem Normalized.basisMatrix_id {X : Pointed F D R} (hX : Normalized X e w b) :
    basisMatrix e w b X (MonoidHom.id F) = 1 := Matrix.ext fun i j => hX j i

theorem Normalized.fixesColumn {X : Pointed F D R} (hX : Normalized X e w b)
    (he : ∀ a, b e a ≠ 0 → w a = 1) (α : F →* F) :
    FixesColumn e (basisMatrix e w b X α) := by
  have h : ∀ a, b e a • X.P (α (w a)) = b e a • X.P (w a) := by
    intro a
    by_cases ha : b e a = 0
    · simp [ha]
    · rw [he a ha, map_one]
  intro i
  simp only [basisMatrix, h, hX e]

theorem basisMatrix_rebase (X : Pointed F D R) (α β : F →* F) (C : (Matrix D D R)ˣ)
    (hc : FixesColumn e (C : Matrix D D R)) :
    basisMatrix e w b (rebase X α C) β =
      (↑C⁻¹ : Matrix D D R) * basisMatrix e w b X (α.comp β) := by
  ext i j
  change (∑ a, b j a • ((↑C⁻¹ : Matrix D D R) * X.P (α (β (w a))) * (C : Matrix D D R))) i e = _
  rw [show (∑ a, b j a • ((↑C⁻¹ : Matrix D D R) * X.P (α (β (w a))) * (C : Matrix D D R))) =
    (↑C⁻¹ : Matrix D D R) * (∑ a, b j a • X.P (α (β (w a)))) * (C : Matrix D D R) by
      simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc], mul_marked hc]
  rfl

theorem pointed_ext {X Y : Pointed F D R} (hP : X.P = Y.P) (hr : X.row = Y.row) : X = Y := by
  cases X
  cases Y
  cases hP
  cases hr
  rfl

theorem rebase_comp (X : Pointed F D R) (α β : F →* F) (C E : (Matrix D D R)ˣ) :
    rebase (rebase X α C) β E = rebase X (α.comp β) (C * E) := by
  apply pointed_ext
  · apply MonoidHom.ext
    intro x
    simp [rebase, mul_assoc]
  · exact vecMul_vecMul _ _ _

theorem rebase_id (X : Pointed F D R) : rebase X (MonoidHom.id F) 1 = X := by
  apply pointed_ext
  · apply MonoidHom.ext
    intro x
    simp [rebase]
  · simp [rebase]

theorem basisMatrix_map {S : Type*} [CommRing S] (f : R →+* S) (X : Pointed F D R)
    (α : F →* F) (i j : D) :
    f.mapMatrix (basisMatrix e w b X α) i j =
      ∑ a, f (b j a) * f.mapMatrix (X.P (α (w a))) i e := by
  change f ((∑ a, b j a • X.P (α (w a))) i e) = _
  simp [Matrix.sum_apply, map_sum, map_mul]

end
end ZilberPink.Trace
