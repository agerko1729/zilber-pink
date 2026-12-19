import ZilberPink.AOStabilizer

/-!
# Orbit bound from a subgroup fixing the trace
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open Arithmetic

variable {G Γ K : Type*} [Group G] [Group Γ] (α : Γ →* MulAut G) (χ : G → K)

theorem finite_trace_of_fixed (H : Subgroup Γ) [H.FiniteIndex]
    (h : ∀ g ∈ H, ∀ y, χ (α g y) = χ y) :
    (traceOrbit α χ).Finite ∧ (traceOrbit α χ).ncard ≤ H.index := by
  classical
  let f (a : Γ ⧸ H) (y : G) := χ (α (Quotient.out a)⁻¹ y)
  have he : traceOrbit α χ = range f := by
    refine Subset.antisymm ?_ fun _ ⟨a,ha⟩ => ⟨(Quotient.out a)⁻¹,ha⟩
    rintro _ ⟨g,rfl⟩
    let a : Γ ⧸ H := ↑g⁻¹
    have hm : (Quotient.out a)⁻¹ * g⁻¹ ∈ H := QuotientGroup.eq.mp (Quotient.out_eq a)
    refine ⟨a,funext fun y => ?_⟩
    have hh := h _ hm (α g y)
    rw [map_mul] at hh
    change χ (α (Quotient.out a)⁻¹ (α g⁻¹ (α g y))) = _ at hh
    rw [map_inv α g] at hh
    exact ((congrArg (fun t => χ (α (Quotient.out a)⁻¹ t)) ((α g).symm_apply_apply y)).symm).trans hh
  rw [he]
  exact ⟨finite_range _,by simpa [Subgroup.index] using (ncard_image_le (f := f) (s := univ))⟩

end
end ZilberPink.Coordinates
