import Mathlib.Analysis.Complex.Basic
import ZilberPink.Filtered
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Matrix.Block

/-!
# Comparing a block matrix with its block diagonal part
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open Matrix Module
namespace LinearCertificate
variable {E F G T : Type} [Fintype E] [Fintype T]

variable (A : Matrix F E ℂ) (B : Matrix G E ℂ) (D : Matrix G T ℂ)

def leftPart (E T : Type) : (E ⊕ T → ℂ) →ₗ[ℂ] (E → ℂ) where
  toFun := fun a => a ∘ Sum.inl
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

local notation "π" => leftPart E T

theorem mem_block_ker (x : E ⊕ T → ℂ) :
    x ∈ (fromBlocks A 0 B D).mulVecLin.ker ↔
      A.mulVec (π x) = 0 ∧ B.mulVec (π x) + D.mulVec (x ∘ Sum.inr) = 0 := by
  change (fromBlocks A 0 B D).mulVec x = 0 ↔ _
  rw [fromBlocks_mulVec,zero_mulVec,add_zero]
  constructor
  · exact fun h => ⟨funext fun i => congrFun h (.inl i),funext fun i => congrFun h (.inr i)⟩
  rintro ⟨h,k⟩
  funext i
  cases i with
  | inl j => exact congrFun h j
  | inr j => exact congrFun k j

theorem projected_ker_le :
    (fromBlocks A 0 B D).mulVecLin.ker.map π ≤ A.mulVecLin.ker := by
  rintro _ ⟨x,hx,rfl⟩
  exact ((mem_block_ker A B D x).mp hx).1

theorem projected_ker_eq :
    (fromBlocks A 0 B D).mulVecLin.ker.map π = A.mulVecLin.ker ↔
      A.mulVecLin.ker.map B.mulVecLin ≤ D.mulVecLin.range := by
  constructor
  · rintro h _ ⟨a,ha,rfl⟩
    rw [←h] at ha
    obtain ⟨x,hx,rfl⟩ := ha
    refine ⟨-(x ∘ Sum.inr),?_⟩
    rw [map_neg]
    exact (eq_neg_of_add_eq_zero_left ((mem_block_ker A B D x).mp hx).2).symm
  intro h
  apply le_antisymm (projected_ker_le A B D)
  intro a ha
  obtain ⟨v,hv⟩ := h (show B.mulVecLin a ∈ _ from ⟨a,ha,rfl⟩)
  refine ⟨Sum.elim a (-v),(mem_block_ker A B D _).mpr ⟨ha,?_⟩,rfl⟩
  change B.mulVecLin a + D.mulVecLin (-v) = 0
  rw [map_neg,hv,add_neg_cancel]

theorem block_iff :
    A.mulVecLin.ker.map B.mulVecLin ≤ D.mulVecLin.range ↔
      (fromBlocks A 0 B D).rank = (fromBlocks A 0 0 D).rank := by
  let H := fun B : Matrix G E ℂ => (fromBlocks A 0 B D).mulVecLin.ker
  have hv : H B ⊓ (π).ker = H 0 ⊓ (π).ker := by
    ext x
    simp only [Submodule.mem_inf,H,mem_block_ker]
    by_cases h : x ∈ (π).ker
    · rw [show π x = 0 from h,mulVec_zero,mulVec_zero,mulVec_zero]
    simp only [h,and_false]
  have ho : (H 0).map π = A.mulVecLin.ker := by
    apply (projected_ker_eq A 0 D).mpr
    rintro _ ⟨a,_,rfl⟩
    change (0 : Matrix G E ℂ).mulVec a ∈ _
    rw [zero_mulVec]
    exact Submodule.zero_mem _
  have hr (C : Matrix G E ℂ) : (fromBlocks A 0 C D).rank + finrank ℂ (H C) =
      finrank ℂ (E ⊕ T → ℂ) := (fromBlocks A 0 C D).mulVecLin.finrank_range_add_finrank_ker
  have hr₁ := hr B
  have hr₀ := hr 0
  have h₁ := ZilberPink.Filtered.map_add_kernel π (H B)
  have h₀ := ZilberPink.Filtered.map_add_kernel π (H 0)
  rw [hv] at h₁
  rw [ho] at h₀
  rw [← projected_ker_eq]
  change (H B).map π = _ ↔ _
  constructor
  · intro he
    rw [he] at h₁
    omega
  intro he
  exact Submodule.eq_of_le_of_finrank_le (projected_ker_le A B D)
    (show finrank ℂ A.mulVecLin.ker ≤ finrank ℂ ((H B).map π) by omega)
end LinearCertificate
end
end ZilberPink.Coordinates
