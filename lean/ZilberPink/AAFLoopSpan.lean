import ZilberPink.ASSquare
import ZilberPink.NFMonodromy

/-!
# The diagonal torus normalizes the loop span
-/

namespace ZilberPink.Coordinates.Variation

open Set HodgeSum

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (z : X)

theorem normalizes_loopSpan {A : Mat r} (h : A ∈ groupNormalizer (V.algebraicMonodromy z)) :
    A ∈ normalizer (V.loopSpan z) := by
  refine ⟨h.1, fun T ht => ?_⟩
  induction ht using Submodule.span_induction with
  | mem T ht =>
    obtain ⟨e, he, rfl⟩ := ht
    exact V.algebraicMonodromy_le_loopSpan z (h.2 _ (mem_matrixClosure _ he))
  | zero => simp
  | add U W _ _ hu hw =>
    rw [mul_add, add_mul]
    exact (V.loopSpan z).add_mem hu hw
  | smul c U _ hu =>
    rw [mul_smul_comm, smul_mul_assoc]
    exact (V.loopSpan z).smul_mem c hu

theorem diagonal_normalizes_span {A : Mat r} (h : A ∈ normalizer (V.loopSpan z)) :
    block A A ∈ normalizer (V.homSpan z) := by
  refine ⟨by rw [block_det]; exact mul_ne_zero h.1 h.1, ?_⟩
  rintro _ ⟨T, ht, rfl⟩
  change block A A * homBlock T * (block A A)⁻¹ ∈ _
  rw [block_inv h.1 h.1, block_mul_homBlock, homBlock_mul_block]
  exact V.homBlock_mem z (h.2 _ ht)

theorem square_loop_normalizes {e : RationalChange (r+r)} (he : e ∈ V.squarePair.monodromyGroup ⟨z,z⟩) :
    e.l ∈ normalizer (V.homSpan z) := by
  obtain ⟨γ, rfl⟩ := he
  rw [V.squarePair_transport]
  exact V.homSpan_normalizer z (mem_matrixClosure _ ⟨_,rfl⟩) (mem_matrixClosure _ ⟨_,rfl⟩)

theorem torus_normalizes_span [IrreducibleSpace X] (hs : M.Smooth) {t : ℂ} (ht : t ≠ 0) :
    torusOperator V.weight V.label (V.H z z) t ∈ normalizer (V.loopSpan z) :=
  V.normalizes_loopSpan z (V.normalMonodromy_smooth hs z (V.torus_subset_genericGroup z
    (torusOperator_mem _ _ _ (V.polarized z z (V.covers z)).basis ht)))

end ZilberPink.Coordinates.Variation
