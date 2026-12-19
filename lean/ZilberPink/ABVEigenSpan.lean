import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Data.Complex.Basic

/-!
# Eigenspaces from a spanning family

The generators may have linear relations or vanish.
Each eigenspace is still spanned by the generators
with the corresponding eigenvalue.
-/

namespace ZilberPink.Coordinates.Jets

open Set Submodule

variable {I E : Type} [AddCommGroup E] [Module ℂ E]

theorem eigenspace_span (v : I → E) (F : Module.End ℂ E) (l : I → ℂ)
    (hv : span ℂ (range v) = ⊤) (hF : ∀ i, F (v i) = l i • v i) (μ : ℂ) :
    F.eigenspace μ = span ℂ (v '' {i | l i = μ}) := by
  let U := span ℂ (v '' {i | l i = μ})
  let W := ⨆ (b : ℂ) (_ : b ≠ μ), F.eigenspace b
  have hi (i) : v i ∈ F.eigenspace (l i) := Module.End.mem_eigenspace_iff.mpr (hF i)
  have hu : U ≤ F.eigenspace μ := by
    apply span_le.mpr
    rintro _ ⟨i,h,rfl⟩
    exact h ▸ hi i
  have ht : ⊤ ≤ U ⊔ W := by
    rw [← hv,span_le]
    rintro _ ⟨i,rfl⟩
    by_cases h : l i = μ
    · exact (le_sup_left : U ≤ U ⊔ W) (subset_span ⟨i,h,rfl⟩)
    exact (le_sup_right : W ≤ U ⊔ W) ((le_iSup₂ (f := fun b (_ : b ≠ μ) => F.eigenspace b) (l i) h) (hi i))
  refine le_antisymm (fun x hx => ?_) hu
  obtain ⟨u,hu',w,hw,he⟩ := mem_sup.mp (ht (mem_top : x ∈ ⊤))
  have he' : w ∈ F.eigenspace μ := by
    rw [← he] at hx
    simpa using (F.eigenspace μ).sub_mem hx (hu hu')
  have hz : w = 0 := (F.eigenspaces_iSupIndep μ).le_bot ⟨he',hw⟩
  rw [← he,hz,add_zero]
  exact hu'

end ZilberPink.Coordinates.Jets
