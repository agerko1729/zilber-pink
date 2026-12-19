import ZilberPink.OrbitComponentCover
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Topology.Maps.Proper.Basic

/-!
# The product of a finite coordinate covering with the identity
-/

namespace ZilberPink.SheetReturns

open Coordinates Set Filter Separation Precision.DiskMoments.FieldCover
open scoped Topology
noncomputable section

variable {n q : ℕ} {π : Fin n → Fin q} {b : ℕ}
open Topology

theorem CoordinateCover.product (C : CoordinateCover π b) (X : Type) [TopologicalSpace X] [T2Space X] :
    IsCoveringMap (Prod.map (id : X → X) C.p) := by
  let f := Prod.map (id : X → X) C.p
  have hp : IsProperMap C.p := isProperMap_iff_isClosedMap_and_compact_fibers.mpr
    ⟨C.covering.continuous,C.closed_map,fun y => (C.finite y).isCompact⟩
  have hc : IsClosedMap f := (isProperMap_id.prodMap hp).isClosedMap
  have hl : IsLocalHomeomorph f := by
    intro x
    obtain ⟨e,he,h⟩ := C.covering.isLocalHomeomorph x.2
    exact ⟨(OpenPartialHomeomorph.refl X).prod e,⟨mem_univ _,he⟩,by dsimp [f]; rw [h]; rfl⟩
  refine Energy.Characters.Equation.finite_cover_of_closed hc hl fun y => ?_
  refine ((finite_singleton y.1).prod (C.finite y.2)).subset (fun x hx => ?_)
  exact ⟨congrArg Prod.fst hx,congrArg Prod.snd hx⟩

end
end ZilberPink.SheetReturns
