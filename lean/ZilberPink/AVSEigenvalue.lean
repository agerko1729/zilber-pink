import ZilberPink.ATTest
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Eigenvalues of a two-sided matrix action

A nonzero intertwiner forces a shared eigenvalue
over an algebraically closed field. No diagonalizability
is required.
-/

namespace ZilberPink.Arithmetic

open Module.End

variable {K : Type*} [Field K] [IsAlgClosed K] {r : ℕ}

private theorem common_eigenvalue (A B T : Module.End K (Fin r → K)) (ht : T ≠ 0)
    (he : ∀ x, B (T x) = T (A x)) :
    ∃ c, A.HasEigenvalue c ∧ B.HasEigenvalue c := by
  let U := T.range
  have hu : U ≠ ⊥ := fun h => ht (LinearMap.range_eq_bot.mp h)
  letI := Submodule.nontrivial_iff_ne_bot.mpr hu
  have hi : ∀ x ∈ U, B x ∈ U := by
    rintro _ ⟨x,rfl⟩
    exact ⟨A x, (he x).symm⟩
  let F : Module.End K U := B.restrict hi
  obtain ⟨c,hc⟩ := F.exists_eigenvalue
  obtain ⟨x,hx⟩ := hc.exists_hasEigenvector
  have hb : B.HasEigenvalue c := hasEigenvalue_of_hasEigenvector
    ⟨mem_eigenspace_iff.mpr (congrArg Subtype.val hx.apply_eq_smul), fun h => hx.2 (Subtype.ext h)⟩
  refine ⟨c,?_,hb⟩
  rw [hasEigenvalue_iff, eigenspace_def]
  intro h
  have hs := LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp h)
  have hf : Function.Surjective (F - c • 1 : Module.End K U) := by
    intro y
    obtain ⟨v,hv⟩ := y.property
    obtain ⟨w,hw⟩ := hs v
    refine ⟨⟨T w,⟨w,rfl⟩⟩, Subtype.ext ?_⟩
    change B (T w) - c • T w = y.val
    change A w - c • w = v at hw
    rw [he, ← map_smul, ← map_sub, hw, hv]
  apply hasEigenvalue_iff.mp hc
  rw [eigenspace_def]
  exact LinearMap.ker_eq_bot.mpr (LinearMap.injective_iff_surjective.mpr hf)

theorem scaled_intertwiner_eigenvalue (A B T : Square K r) {c : K} (hc : c ≠ 0) (ht : T ≠ 0)
    (he : B * T = c • (T * A)) :
    ∃ μ, HasEigenvalue A.mulVecLin μ ∧ HasEigenvalue B.mulVecLin (c * μ) := by
  have hn : T.mulVecLin ≠ 0 := by
    intro h
    apply ht
    apply Matrix.ext_iff_mulVec.mpr
    intro x
    rw [Matrix.zero_mulVec]
    exact LinearMap.congr_fun h x
  have h (x : Fin r → K) : (c⁻¹ • B.mulVecLin) (T.mulVecLin x) = T.mulVecLin (A.mulVecLin x) := by
    change c⁻¹ • B.mulVec (T.mulVec x) = T.mulVec (A.mulVec x)
    rw [Matrix.mulVec_mulVec, he, Matrix.smul_mulVec, inv_smul_smul₀ hc, Matrix.mulVec_mulVec]
  obtain ⟨μ,ha,hb⟩ := common_eigenvalue A.mulVecLin (c⁻¹ • B.mulVecLin) T.mulVecLin hn h
  obtain ⟨x,hx⟩ := hb.exists_hasEigenvector
  refine ⟨μ,ha,hasEigenvalue_of_hasEigenvector ⟨mem_eigenspace_iff.mpr ?_,hx.2⟩⟩
  have ht' := hx.apply_eq_smul
  change c⁻¹ • B.mulVecLin x = μ • x at ht'
  rw [mul_smul, ← ht', smul_inv_smul₀ hc]

end ZilberPink.Arithmetic
