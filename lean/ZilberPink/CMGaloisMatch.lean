import ZilberPink.CMParameterIndex
import ZilberPink.LegendreDeltaIntegral

/-!
# Finite representatives for automorphisms on prescribed algebraic numbers
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

theorem exceptional_j_algebraic {x : ℂ} (hx : x ∈ exceptional) : IsAlgebraic ℚ (jInvariant x) :=
  (show IsIntegral ℚ _ from (exceptional_integral_j hx).tower_top).isAlgebraic

theorem finite_matching {F : Set ℂ} (hf : F.Finite) (h : ∀ x ∈ F, IsAlgebraic ℚ x) :
    ∃ U : Set (ℂ ≃+* ℂ), U.Finite ∧ ∀ σ : ℂ ≃+* ℂ, ∃ τ ∈ U, EqOn σ τ F := by
  letI := hf.to_subtype
  let f := fun (σ : ℂ ≃+* ℂ) (x : F) => σ x.val
  have hv : (range f).Finite := by
    refine (Set.Finite.pi' (fun x : F => finite_conjugates (h x x.property))).subset ?_
    rintro _ ⟨σ,rfl⟩ x
    exact ⟨σ,rfl⟩
  letI := hv.to_subtype
  choose g hg using fun x : range f => x.property
  refine ⟨range g,finite_range _,fun σ => ?_⟩
  let t : range f := ⟨f σ,mem_range_self _⟩
  exact ⟨g t,mem_range_self _,fun x hx => congrFun (hg t).symm ⟨x,hx⟩⟩
end
end ZilberPink.Legendre
