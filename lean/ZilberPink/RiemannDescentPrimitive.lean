import ZilberPink.RiemannDescentBack
import ZilberPink.AALNumberField
import Mathlib.FieldTheory.PrimitiveElement

/-!
# A finite set of algebraic coefficients can be distinguished by one label
-/

namespace ZilberPink.RiemannCover

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover Energy
namespace Model

variable {P : Finset ℂ} {z : punctured P} {n : ℕ} {M : Model P n}

theorem primitive_label (S : Finset ℂ) (hs : ∀ a ∈ S, IsAlgebraic ℚ a) :
    ∃ a : ℂ, (range (fun σ : ℂ ≃+* ℂ => σ a)).Finite ∧
      ∀ σ : ℂ ≃+* ℂ, σ a = a → ∀ b ∈ S, σ b = b := by
  let K := IntermediateField.adjoin ℚ (S : Set ℂ)
  haveI : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin (fun w hw => (hs w hw).isIntegral)
  obtain ⟨a,ha⟩ := Field.exists_primitive_element ℚ K
  let q (σ : ℂ ≃+* ℂ) := σ.toRingHom.toRatAlgHom.comp K.val
  refine ⟨a.val,(finite_range (fun φ : K →ₐ[ℚ] ℂ => φ a)).subset ?_,?_⟩
  · rintro _ ⟨σ,rfl⟩
    exact ⟨q σ,rfl⟩
  intro σ he b hb
  let c : K := ⟨b,IntermediateField.subset_adjoin _ _ hb⟩
  have hc : c ∈ IntermediateField.adjoin ℚ {a} := by rw [ha]; trivial
  change q σ c = K.val c
  refine IntermediateField.adjoin_induction ℚ (p := fun t _ => q σ t = K.val t) ?_ ?_ ?_ ?_ ?_ hc
  · rintro _ rfl
    exact he
  · intro y
    exact ((q σ).commutes y).trans (K.val.commutes y).symm
  · intro _ _ _ _ hx hy
    rw [map_add,map_add,hx,hy]
  · intro _ _ hx
    rw [map_inv₀,map_inv₀,hx]
  · intro _ _ _ _ hx hy
    rw [map_mul,map_mul,hx,hy]

end Model

end
end ZilberPink.RiemannCover
