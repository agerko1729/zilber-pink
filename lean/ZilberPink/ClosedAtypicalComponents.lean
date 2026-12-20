import ZilberPink.AlgebraicZilberPink
import ZilberPink.GenericFibers

/-!
# Maximal members of a countable algebraic family are the components of its locus
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

variable (B : ModelObj) {U : Set (Subvariety B.X)}

theorem covered_by_one (hU : U.Countable) {Y : Subvariety B.X} (hY : (Y : Set B.X) ⊆ locus U) :
    ∃ Z ∈ U, Y ≤ Z := by
  by_contra! h
  letI := B.M.locallyCompactSpace_points
  obtain ⟨x,hx,hn⟩ := B.M.exists_avoiding_countable Y (hU.image (fun Z : Subvariety B.X => (Z : Set B.X)))
    (by rintro _ ⟨Z,hZ,rfl⟩; exact ⟨Z.isClosed,h Z hZ⟩)
  obtain ⟨Z,hZ,hxZ⟩ := mem_iUnion₂.mp (hY hx)
  exact hn ⟨_,⟨Z,hZ,rfl⟩,hxZ⟩

theorem maximal_inside_locus (hU : U.Countable) :
    maximalMembers (inside (locus U)) = maximalMembers U := by
  have hh : U ⊆ inside (locus U) := fun Z hZ _ hx => mem_iUnion₂.mpr ⟨Z,hZ,hx⟩
  ext Y
  constructor
  · rintro ⟨hY,hm⟩
    obtain ⟨Z,hZ,hl⟩ := covered_by_one B hU hY
    have he : Y = Z := by
      by_contra hn
      exact hm Z (hh hZ) (lt_of_le_of_ne hl hn)
    exact ⟨he.symm ▸ hZ,fun W hW => hm W (hh hW)⟩
  rintro ⟨hY,hm⟩
  refine ⟨hh hY,fun Z hZ hl => ?_⟩
  obtain ⟨W,hW,he⟩ := covered_by_one B hU hZ
  exact hm W hW (hl.trans_le he)

theorem closed_locus_iff_finite (hU : U.Countable) : IsClosed (locus U) ↔ FiniteUnion U := by
  letI := B.M.noetherian
  constructor
  · intro h
    apply (finiteUnion_iff_maximal B.smooth.1).mpr
    rw [← maximal_inside_locus B hU]
    exact finite_maximalMembers_inside h
  exact fun h => (finiteLocus_of_finite_max B.smooth.1 _ h.finite_maximal).2.2

end
end ZilberPink.Coordinates
