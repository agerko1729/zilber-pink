import ZilberPink.ParameterPrincipal

/-!
# Algebraic description of the entire connected component of the root cover
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open Separation Polynomial
namespace Equation

namespace System
open Coordinates PathCover
variable {P : Finset ℂ} {n : ℕ} (S : System P n) (b : S.graph)

theorem component_of_principal (v : S.principal b) : S.recover b v ∈ pathComponent b := by
  letI : PreconnectedSpace (S.principal b) :=
    Subtype.preconnectedSpace (PrimeChart.isPreconnected_locus_ne (S.componentPrime b) (cut n P))
  have hb : b ∈ range (S.recover b) := by
    refine ⟨⟨S.position b (S.center b),S.position_mem b (S.center b)⟩,S.injective_embed ?_⟩
    exact S.embed_recover b _
  rw [pathComponent_eq_connectedComponent]
  exact (isPreconnected_range (S.continuous_recover b)).subset_connectedComponent hb (mem_range_self v)

def principalEquiv : S.Curve b ≃ₜ S.principal b where
  toFun x := ⟨S.position b x,S.position_mem b x⟩
  invFun v := ⟨S.recover b v,S.component_of_principal b v⟩
  left_inv _ := Subtype.ext (S.injective_embed (S.embed_recover b _))
  right_inv v := Subtype.ext (S.embed_recover b v)
  continuous_toFun := (S.continuous_embed.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (S.continuous_recover b).subtype_mk _

theorem algebraic : range (S.position b) = S.principal b := by
  ext v
  refine ⟨by rintro ⟨x,rfl⟩; exact S.position_mem b x,fun h => ?_⟩
  exact ⟨(S.principalEquiv b).symm ⟨v,h⟩,S.embed_recover b _⟩

end System

end Equation
end
end ZilberPink.Energy.Characters
