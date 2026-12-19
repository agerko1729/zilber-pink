import ZilberPink.MXPair
import ZilberPink.MXGroup
import ZilberPink.ARRegularHom

/-!
# Blockwise conjugation of joint point groups

Blockwise conjugation is multiplicative on the block group
and takes the joint torus to a single weight-zero torus.
-/

namespace ZilberPink.Coordinates.JointFrame

open HodgeSum Set

variable {r s u v : ℕ} (J : JointFrame r u)

theorem action_block (L : JointFrame r u) (R : JointFrame s v) {A : Mat r} {B : Mat s}
    (hA : A.det ≠ 0) (hB : B.det ≠ 0) :
    (L.plus R).action (block A B) = block (L.action A) (R.action B) := by
  rw [action, block_inv hA hB, pair_block]
  rfl

theorem action_one : J.action 1 = 1 := by
  induction J with
  | single => exact EndHodge.action_one
  | @plus r s u v L R hl hr =>
    rw [← block_one (r := r) (s := s) (R := ℂ), action_block L R (by simp) (by simp), hl, hr, block_one]

theorem action_mul {A B : Mat r} (hA : A ∈ J.blockGroup) (hB : B ∈ J.blockGroup) :
    J.action (A * B) = J.action A * J.action B := by
  induction J with
  | single => exact EndHodge.action_mul A B
  | plus L R hl hr =>
    obtain ⟨hA, C, hc, D, hd, rfl⟩ := hA
    obtain ⟨hB, E, he, F, hf, rfl⟩ := hB
    rw [block_det, mul_ne_zero_iff] at hA hB
    have hp : (C * E).det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero hA.1 hB.1
    have hq : (D * F).det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero hA.2 hB.2
    rw [block_mul, action_block L R hp hq, action_block L R hA.1 hA.2, action_block L R hB.1 hB.2,
      block_mul, hl ⟨hA.1, hc⟩ ⟨hB.1, he⟩, hr ⟨hA.2, hd⟩ ⟨hB.2, hf⟩]

theorem regularHom {G : Set (Mat r)} (h : G ⊆ J.blockGroup) : RegularHom G J.action where
  regular := J.action_regular
  one := J.action_one
  mul _ hA _ hB := J.action_mul (h hA) (h hB)
  map σ A hA := by
    have he : (A.map σ)⁻¹ = (A⁻¹).map σ := (EndHodge.map_inv σ.toRingHom (h hA).1).symm
    rw [action, he, pair_map]
    rfl

theorem action_torus (z : ℂ) (hz : z ≠ 0) :
    J.action (J.torus z) = torusOperator 0 J.endLabel J.endBasis z := by
  induction J with
  | single w a B hB => exact EndHodge.action_torusOperator w a hB hz
  | plus L R hl hr =>
    rw [torus, endLabel, endBasis, action_block L R (L.torus_ne z hz) (R.torus_ne z hz), hl, hr,
      torus_block 0 _ _ L.endBasis_ne R.endBasis_ne]

end ZilberPink.Coordinates.JointFrame
