import ZilberPink.MXFrame

/-!
# Diagonal blocks as a rational subgroup

The equations are the vanishing of the forbidden entries. Arc
tangents of every subgroup satisfy the same linear conditions.
-/

namespace ZilberPink.Coordinates.JointFrame

open HodgeSum Filter Set
open scoped Topology

variable {r u : ℕ} (J : JointFrame r u)

/-- An entry required to be zero by the block decomposition. -/
def Forbidden (i j : Fin r) : Prop := ∀ A ∈ J.blocks, A i j = 0

theorem mem_blocks_of_zero {A : Mat r} (h : ∀ i j, J.Forbidden i j → A i j = 0) :
    A ∈ J.blocks := by
  induction J with
  | single => exact mem_univ _
  | plus L R hl hr =>
    refine ⟨firstMat A, hl ?_, secondMat A, hr ?_, (block_of_zero ?_ ?_).symm⟩
    · intro i j hij
      apply h
      rintro _ ⟨C, hc, D, _, rfl⟩
      exact (block_ll C D i j).trans (hij C hc)
    · intro i j hij
      apply h
      rintro _ ⟨C, _, D, hd, rfl⟩
      exact (block_rr C D i j).trans (hij D hd)
    · intro i j
      apply h
      rintro _ ⟨C, _, D, _, rfl⟩
      exact block_lr C D i j
    · intro i j
      apply h
      rintro _ ⟨C, _, D, _, rfl⟩
      exact block_rl C D i j

def blockGroup : Set (Mat r) := {A | A.det ≠ 0 ∧ A ∈ J.blocks}

theorem rational_blockGroup : RationalGroup J.blockGroup where
  equations := by
    let E : Set (MvPolynomial (Fin r × Fin r) ℚ) :=
      {p | ∃ i j, J.Forbidden i j ∧ p = MvPolynomial.X (i, j)}
    refine ⟨E, Set.ext fun A => ?_⟩
    constructor
    · refine fun h => ⟨h.1, ?_⟩
      rintro _ ⟨i, j, hij, rfl⟩
      simpa only [MvPolynomial.eval₂_X] using hij A h.2
    · refine fun h => ⟨h.1, J.mem_blocks_of_zero fun i j hij => ?_⟩
      have he := h.2 _ (show MvPolynomial.X (i, j) ∈ E from ⟨i, j, hij, rfl⟩)
      simpa only [MvPolynomial.eval₂_X] using he
  one_mem := ⟨by simp, J.one_blocks⟩
  mul_mem A hA B hB := ⟨by rw [Matrix.det_mul]; exact mul_ne_zero hA.1 hB.1,
    J.mul_blocks hA.2 hB.2⟩
  inverse_mem A hA := by
    have hu := isUnit_iff_ne_zero.mpr hA.1
    have hi := A.mul_nonsing_inv hu
    refine ⟨A⁻¹, ⟨?_, J.inv_blocks hA.2 hA.1⟩, hi, A.nonsing_inv_mul hu⟩
    intro he
    have hd := congrArg Matrix.det hi
    simp only [Matrix.det_mul, he, mul_zero, Matrix.det_one, zero_ne_one] at hd

theorem lie_subset_blocks {G : Set (Mat r)} (h : G ⊆ J.blocks) : lie G ⊆ J.blocks := by
  rintro X ⟨f, _, hf, hd⟩
  apply J.mem_blocks_of_zero
  intro i j hij
  have he : (fun z => f z i j) =ᶠ[𝓝 0] fun _ => 0 := hf.mono fun z hz => hij (f z) (h hz)
  rw [← (hd i j).2, he.deriv_eq, deriv_const]

end ZilberPink.Coordinates.JointFrame
