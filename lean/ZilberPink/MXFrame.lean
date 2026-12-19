import ZilberPink.MXBlock
import ZilberPink.ENAction

/-!
# A joint frame for pure Hodge structures of possibly different weights

One torus parameter acts simultaneously in all blocks. The second
dimension is the sum of the individual squared ranks. No off-diagonal
Hom spaces occur in the endomorphism construction.
-/

namespace ZilberPink.Coordinates

open HodgeSum Set

inductive JointFrame : ℕ → ℕ → Type where
  | single {r : ℕ} (w : ℤ) (a : Fin r → ℤ) (B : Mat r) (h : B.det ≠ 0) : JointFrame r (r * r)
  | plus {r s u v : ℕ} (L : JointFrame r u) (R : JointFrame s v) : JointFrame (r + s) (u + v)

namespace JointFrame

variable {r s u v : ℕ}

def label : {r u : ℕ} → JointFrame r u → Fin r → ℤ
  | _, _, .single _ a _ _ => a
  | _, _, .plus L R => Fin.append L.label R.label

def basis : {r u : ℕ} → JointFrame r u → Mat r
  | _, _, .single _ _ B _ => B
  | _, _, .plus L R => block L.basis R.basis

noncomputable def torus : {r u : ℕ} → JointFrame r u → ℂ → Mat r
  | _, _, .single w a B _ => torusOperator w a B
  | _, _, .plus L R => fun z => block (L.torus z) (R.torus z)

def endLabel : {r u : ℕ} → JointFrame r u → Fin u → ℤ
  | _, _, .single _ a _ _ => EndHodge.label a
  | _, _, .plus L R => Fin.append L.endLabel R.endLabel

noncomputable def endBasis : {r u : ℕ} → JointFrame r u → Mat u
  | _, _, .single _ _ B _ => EndHodge.action B
  | _, _, .plus L R => block L.endBasis R.endBasis

/-- All matrices supported on the individual diagonal blocks. -/
def blocks : {r u : ℕ} → JointFrame r u → Set (Mat r)
  | _, _, .single .. => univ
  | _, _, .plus L R => {T | ∃ A ∈ L.blocks, ∃ B ∈ R.blocks, T = block A B}

variable (J : JointFrame r u)

theorem basis_ne : J.basis.det ≠ 0 := by
  induction J with
  | single _ _ _ h => exact h
  | plus _ _ hl hr => rw [basis, block_det]; exact mul_ne_zero hl hr

theorem endBasis_ne : J.endBasis.det ≠ 0 := by
  induction J with
  | single _ _ _ h => exact EndHodge.action_det_ne h
  | plus _ _ hl hr => rw [endBasis, block_det]; exact mul_ne_zero hl hr

theorem torus_ne (z : ℂ) (hz : z ≠ 0) : (J.torus z).det ≠ 0 := by
  induction J with
  | single w a B h => exact torus_invertible w a B h (torusOperator_mem w a B h hz)
  | plus _ _ hl hr => rw [torus, block_det]; exact mul_ne_zero hl hr

theorem torus_blocks (z : ℂ) : J.torus z ∈ J.blocks := by
  induction J with
  | single => exact mem_univ _
  | plus _ _ hl hr => exact ⟨_, hl, _, hr, rfl⟩

theorem one_blocks : 1 ∈ J.blocks := by
  induction J with
  | single => exact mem_univ _
  | plus _ _ hl hr => exact ⟨1, hl, 1, hr, block_one.symm⟩

theorem mul_blocks {A B : Mat r} (hA : A ∈ J.blocks) (hB : B ∈ J.blocks) : A * B ∈ J.blocks := by
  induction J with
  | single => exact mem_univ _
  | plus _ _ hl hr =>
    obtain ⟨C, hc, D, hd, rfl⟩ := hA
    obtain ⟨E, he, F, hf, rfl⟩ := hB
    exact ⟨_, hl hc he, _, hr hd hf, block_mul ..⟩

theorem inv_blocks {A : Mat r} (hA : A ∈ J.blocks) (hd : A.det ≠ 0) : A⁻¹ ∈ J.blocks := by
  induction J with
  | single => exact mem_univ _
  | plus _ _ hl hr =>
    obtain ⟨C, hc, D, he, rfl⟩ := hA
    rw [block_det, mul_ne_zero_iff] at hd
    exact ⟨_, hl hc hd.1, _, hr he hd.2, block_inv hd.1 hd.2⟩

end JointFrame
end ZilberPink.Coordinates
