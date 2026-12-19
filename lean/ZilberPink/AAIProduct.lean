import ZilberPink.AAIBlocks
import ZilberPink.MTBlock

/-!
# Permutation and multiplication of the sheet matrices
-/

namespace ZilberPink.Coordinates.DirectImage

open Segre

variable {q r : ℕ} {K : Type*} [CommRing K] (σ τ : Equiv.Perm (Fin q))
    (B C : Fin q → Block r K)

theorem blocks_mul : blocks σ B * blocks τ C = blocks (σ.trans τ) (fun i => B i * C (σ i)) := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  apply slot_ext
  intro i
  rw [← Matrix.mulVec_mulVec, slot_blocks, slot_blocks, slot_blocks, Matrix.mulVec_mulVec]
  rfl

def diag := blocks (Equiv.refl _) B

@[simp] theorem diag_apply (i j : Fin q) (a b : Fin r) :
    diag B (index i a) (index j b) = if i = j then B i a b else 0 := blocks_apply ..

@[simp] theorem slot_diag (v : Fin (q*r) → K) (i : Fin q) :
    slot ((diag B).mulVec v) i = (B i).mulVec (slot v i) := slot_blocks ..

theorem diag_one : diag (fun _ : Fin q => (1 : Block r K)) = 1 := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  exact slot_ext fun _ => by rw [slot_diag, Matrix.one_mulVec, Matrix.one_mulVec]

theorem diag_mul : diag B * diag C = diag (fun i => B i * C i) := blocks_mul ..

theorem diag_det_ne {F : Type*} [Field F] {T : Fin q → Block r F} (h : ∀ i, (T i).det ≠ 0) :
    (diag T).det ≠ 0 := by
  have he : diag T * diag (fun i => (T i)⁻¹) = 1 := by
    rw [diag_mul, funext (fun i => (T i).mul_nonsing_inv (isUnit_iff_ne_zero.mpr (h i))), diag_one]
  intro hn
  have hh := congrArg Matrix.det he
  rw [Matrix.det_mul, hn, zero_mul, Matrix.det_one] at hh
  exact zero_ne_one hh

end ZilberPink.Coordinates.DirectImage
