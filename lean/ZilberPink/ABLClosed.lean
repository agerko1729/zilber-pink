import ZilberPink.ABLLocus
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Instances.Matrix
import Mathlib.NumberTheory.Padics.ProperSpace

/-!
# Compact closure of a dyadic group of matrices

The closure is taken in the group of units. It preserves
every rational polynomial relation of the original group.
-/

namespace ZilberPink.DyadicOrbit.MatrixRows

open Set RationalLocus
noncomputable section

variable {Γ : Type} [Group Γ] {r : ℕ} (τ : Γ →* Square ℤ_[2] r)

def closedGroup : Subgroup (Square ℤ_[2] r)ˣ := τ.toHomUnits.range.topologicalClosure

def closedMatrices : closedGroup τ →* Square ℤ_[2] r :=
  (Units.coeHom _).comp (closedGroup τ).subtype

theorem compact_closedGroup : IsCompact (closedGroup τ : Set (Square ℤ_[2] r)ˣ) := by
  letI : CompactSpace (Square ℤ_[2] r) := inferInstanceAs (CompactSpace (Fin r → Fin r → ℤ_[2]))
  exact τ.toHomUnits.range.isClosed_topologicalClosure.isCompact

theorem range_closedMatrices : range (closedMatrices τ) = closure (range τ) := by
  have h : range (closedMatrices τ) = Units.val '' (closedGroup τ : Set (Square ℤ_[2] r)ˣ) := by
    ext g
    exact ⟨fun ⟨v,hv⟩ => ⟨v.val,v.property,hv⟩,fun ⟨v,hv,he⟩ => ⟨⟨v,hv⟩,he⟩⟩
  rw [h]
  apply Set.Subset.antisymm
  · rintro _ ⟨v,hv,rfl⟩
    have hm : (τ.toHomUnits.range : Set (Square ℤ_[2] r)ˣ) ⊆ Units.val ⁻¹' closure (range τ) := by
      rintro _ ⟨g,rfl⟩
      exact subset_closure (mem_range_self g)
    exact closure_minimal hm (isClosed_closure.preimage Units.continuous_val) hv
  apply closure_minimal _ ((compact_closedGroup τ).image Units.continuous_val).isClosed
  rintro _ ⟨g,rfl⟩
  exact ⟨τ.toHomUnits g,subset_closure (mem_range_self g),rfl⟩

theorem closedMatrices_points {G : Set (Coordinates.Mat r)}
    (hτ : ∀ g, (τ g).map (algebraMap ℤ_[2] ℚ_[2]) ∈ points ℚ_[2] G) (g : closedGroup τ) :
    (closedMatrices τ g).map (algebraMap ℤ_[2] ℚ_[2]) ∈ points ℚ_[2] G := by
  let F := algebraMap ℤ_[2] ℚ_[2]
  constructor
  · exact ((Matrix.isUnit_iff_isUnit_det _).mp (g.val.isUnit.map F.mapMatrix)).ne_zero
  intro p hp
  let t := fun T : Square ℤ_[2] r => coordinates (T.map F)
  have ht : Continuous t := continuous_pi fun i =>
    continuous_subtype_val.comp ((continuous_apply i.2).comp (continuous_apply i.1))
  have hc : IsClosed {T | MvPolynomial.eval₂ (algebraMap ℚ ℚ_[2]) (t T) p = 0} := by
    simp only [← MvPolynomial.eval_map]
    exact isClosed_eq ((MvPolynomial.continuous_eval _).comp ht) continuous_const
  apply closure_minimal _ hc (show closedMatrices τ g ∈ closure (range τ) from
    range_closedMatrices τ ▸ mem_range_self g)
  rintro _ ⟨j,rfl⟩
  exact (hτ j).2 p hp

end
end ZilberPink.DyadicOrbit.MatrixRows
