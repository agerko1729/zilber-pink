import ZilberPink.AAIDyadic
import ZilberPink.AOStabilizer

/-!
# From integral coefficients to the matrix trace orbit

The trace belongs to the original system. The coefficient
in a pointed state is required to reproduce it on ordinary
elements. The acting group is the same at every precision.
-/

namespace ZilberPink.Trace

open Set Arithmetic

variable {G Γ : Type} [Group G] [Group Γ] {r : ℕ}
    (ρ : G →* Matrix (Fin r) (Fin r) ℤ) (α : Γ → MulAut (Completion G))

theorem finite_matrixOrbit_iff :
    (traceOrbit α (matrixTrace (dyadic ρ))).Finite ↔
      (range (fun g : Γ => dyadicCharacter ρ ∘ α g⁻¹)).Finite := by
  let F := fun χ : Completion G → ℤ_[2] => fun x => algebraMap ℤ_[2] ℚ_[2] (χ x)
  have hi : Function.Injective F := fun _ _ he =>
    funext fun x => Subtype.ext (congrFun he x)
  have he : traceOrbit α (matrixTrace (dyadic ρ)) =
      F '' range (fun g : Γ => dyadicCharacter ρ ∘ α g⁻¹) := by
    apply Subset.antisymm
    · rintro _ ⟨g,rfl⟩
      refine ⟨_,mem_range_self g⁻¹,?_⟩
      rw [inv_inv]
      exact funext fun x => (trace_dyadic ρ _).symm
    rintro _ ⟨_,⟨g,rfl⟩,rfl⟩
    exact ⟨g⁻¹,funext fun x => trace_dyadic ρ _⟩
  rw [he]
  exact ⟨fun h => Set.Finite.of_injOn (mapsTo_image F _) hi.injOn h, fun h => h.image F⟩

end ZilberPink.Trace
