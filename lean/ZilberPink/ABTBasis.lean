import Mathlib.LinearAlgebra.Basis.Submodule
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.Data.Complex.Basic

/-!
# A complex basis generating the given integral lattice

Use the actual integer span of the generators. The input
on linear independence excludes extra integer rank from
complex relations without rational descent.
-/

namespace ZilberPink.Coordinates.Jets

open Module Set Submodule
noncomputable section

variable {I E : Type} [AddCommGroup E] [Module ℂ E] (v : I → E) (L : Submodule ℤ E)
    [Module.Free ℤ L] [Module.Finite ℤ L]

theorem basis_of_integral_span (hL : L = span ℤ (range v)) (hv : span ℂ (range v) = ⊤)
    (hi : ∀ m (b : Fin m → L), LinearIndependent ℤ b → LinearIndependent ℂ (fun i => (b i).val)) :
    finrank ℤ L = finrank ℂ E ∧ ∃ b : Basis (Fin (finrank ℂ E)) ℂ E,
      span ℤ (range b) = L ∧ ∀ i j, ∃ t : ℤ, (t:ℂ) = b.repr (v i) j := by
  let B := finBasis ℤ L
  let w := L.subtype ∘ B
  have he : span ℤ (range w) = L := by
    rw [show w = L.subtype ∘ B from rfl,range_comp,span_image,B.span_eq,map_subtype_top]
  have hw : LinearIndependent ℂ w := hi _ B B.linearIndependent
  have hs : ⊤ ≤ span ℂ (range w) := by
    have ht : L ≤ (span ℂ (range w)).restrictScalars ℤ := by
      exact he.ge.trans (span_le.mpr subset_span)
    rw [← hv]
    exact span_le.mpr (fun _ h => ht (hL.symm ▸ subset_span h))
  let b := Basis.mk hw hs
  have hd : finrank ℤ L = finrank ℂ E := by
    simpa only [Fintype.card_fin] using (finrank_eq_card_basis b).symm
  refine ⟨hd,?_⟩
  rw [← hd]
  have hb : span ℤ (range b) = L := by
    simpa only [b,Basis.coe_mk] using he
  refine ⟨b,hb,fun i j => ?_⟩
  have ht : v i ∈ span ℤ (range b) := by rw [hb,hL]; exact subset_span (mem_range_self i)
  exact (b.mem_span_iff_repr_mem ℤ _).mp ht j

end
end ZilberPink.Coordinates.Jets
