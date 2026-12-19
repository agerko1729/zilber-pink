import ZilberPink.RiemannModelPoints

/-!
# The algebraic model carries the topology of the given cover
-/

namespace ZilberPink.RiemannCover

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover Energy
namespace Sheets
variable {Ω : Type} [TopologicalSpace Ω] {P : Finset ℂ} {π : Ω → punctured P}
    (S : Sheets π)

open Coordinates Characters.Equation
namespace CoordinatesOn
variable {S} {n : ℕ} (F : S.CoordinatesOn n)

variable [ConnectedSpace Ω] [T2Space Ω]

def graph (x : Ω) : F.affine := ⟨F.pos x,F.pos_mem x⟩

theorem graph_bijective : Bijective F.graph := by
  refine ⟨fun _ _ e => F.pos_inj (congrArg Subtype.val e),fun u => ?_⟩
  obtain ⟨x,h⟩ := F.realized u
  exact ⟨x,Subtype.ext h⟩

omit [T2Space Ω] in
theorem graph_cont : Continuous F.graph := F.cont.subtype_mk _

theorem graph_proper : IsProperMap F.graph := by
  have hc : Continuous F.t := ((continuous_apply (0 : Fin (n+1))).comp continuous_subtype_val).subtype_mk _
  refine isProperMap_of_comp_of_t2 F.graph_cont hc ?_
  have he : F.t ∘ F.graph = π := rfl
  rw [he,isProperMap_iff_isClosedMap_and_compact_fibers]
  exact ⟨S.cover.continuous,closed_constant_fibers S.cover.isLocalHomeomorph S.size,
    fun u => (S.size u).1.isCompact⟩

def affineEquiv : Ω ≃ₜ F.affine :=
  (Equiv.ofBijective F.graph F.graph_bijective).toHomeomorphOfContinuousClosed F.graph_cont F.graph_proper.isClosedMap

abbrev Space := Principal.Space F.spec (System.cut n P)
abbrev model := Principal.model F.spec (System.cut n P)

def points : Ω ≃ₜ F.model.Points := F.affineEquiv.trans (Principal.points _ _)

theorem chart_points (x : Ω) : F.model.chart 0 (F.model.value (F.points x)) = Fin.cons 1 (F.pos x) :=
  Principal.chart_points _ _ _

theorem chart_value (u : F.model.Points) :
    F.model.chart 0 (F.model.value u) = Fin.cons 1 (F.pos (F.points.symm u)) := by
  rw [← F.chart_points,F.points.apply_symm_apply]

end CoordinatesOn

end Sheets

end
end ZilberPink.RiemannCover
