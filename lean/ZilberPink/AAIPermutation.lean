import ZilberPink.AAISpaces

/-!
# Hodge compatibility and isometry on permuted sheets
-/

namespace ZilberPink.Coordinates.DirectImage

open Set

variable {q r : ℕ} (σ : Equiv.Perm (Fin q)) (A : Fin q → Mat r)

theorem isometry_blocks {Q R : Fin q → Block r ℚ}
    (h : ∀ i u v, pairing (Q i) ((A i).mulVec u) ((A i).mulVec v) = pairing (R (σ i)) u v)
    (u v : Vec (q*r)) :
    pairing (diag Q) ((blocks σ A).mulVec u) ((blocks σ A).mulVec v) = pairing (diag R) u v := by
  simp only [pairing_diag, slot_blocks, h]
  exact Equiv.sum_comp σ (fun i => pairing (R i) (slot u i) (slot v i))

theorem piece_blocks {B C : Fin q → Mat r} {a : Fin r → ℤ} {p : ℤ}
    (h : ∀ i, (A i).mulVec '' piece a (C (σ i)) p = piece a (B i) p) :
    (blocks σ A).mulVec '' piece (labels a q) (diag C) p = piece (labels a q) (diag B) p := by
  ext v
  constructor
  · rintro ⟨u,hu,rfl⟩
    rw [mem_piece] at hu ⊢
    intro i
    rw [slot_blocks, ← h i]
    exact mem_image_of_mem _ (hu (σ i))
  intro hv
  rw [mem_piece] at hv
  have hy (i : Fin q) : ∃ x ∈ piece a (C (σ i)) p, (A i).mulVec x = slot v i := by
    change slot v i ∈ (A i).mulVec '' _
    rw [h i]
    exact hv i
  choose x hx he using hy
  refine ⟨join (fun i => x (σ.symm i)), (mem_piece ..).mpr (fun i => ?_), slot_ext fun i => ?_⟩
  · rw [slot_join]
    simpa only [Equiv.apply_symm_apply] using hx (σ.symm i)
  rw [slot_blocks, slot_join, Equiv.symm_apply_apply, he]

end ZilberPink.Coordinates.DirectImage
