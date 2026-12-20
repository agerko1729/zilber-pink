import ZilberPink.BKUCMTile
import ZilberPink.AndreSpecialCurves
import ZilberPink.CorrespondencePointCurves

/-!
# On the reciprocal curve, drops of exactly one are Zariski dense
-/

namespace ZilberPink.Legendre.Reciprocal

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates AffineLine

theorem first_cm_infinite : {u : Line | coord u ∈ exceptional}.Infinite := by
  intro h
  apply PeriodSquare.infinite_CM_parameters
  let A := (coord '' {u : Line | coord u ∈ exceptional}) ∪ (poles : Set ℂ)
  have ha : A.Finite := (h.image _).union poles.finite_toSet
  have hb : ((coord : Space twice → ℂ) ⁻¹' A).Finite := ha.preimage coord_injective.injOn
  refine hb.subset fun u hu => ?_
  by_cases hh : coord u ∈ poles
  · exact .inr hh
  exact .inl ⟨of _ hh,hu,rfl⟩

theorem dense_one : Dense {u : Line | system.pointOrbitRank u = 1} := by
  have hi : {u : Line | system.pointOrbitRank u = 1}.Infinite := by
    intro h
    apply first_cm_infinite
    refine (h.union finite_simultaneous).subset fun u hu => ?_
    have ht : system.pointOrbitRank u ≤ 1 := by
      rw [show system.pointOrbitRank u = _ from left.pairRank_eq right u]
      exact (PeriodSquare.pairRank_le_one_iff ..).mpr (.inl hu)
    have hp : 0 ≤ system.pointOrbitRank u := Filtered.rank_nonneg _ _
    by_cases hn : system.pointOrbitRank u = 0
    · exact .inr ((left.rank_zero_pair right u).mp hn)
    exact .inl (show system.pointOrbitRank u = 1 by omega)
  intro x
  by_contra hn
  have hh : ¬ (whole Line : Set Line) ⊆ closure {u | system.pointOrbitRank u = 1} :=
    fun h => hn (h (mem_univ x))
  exact hi (((model poles).finite_proper_curve (sdim_whole poles).le isClosed_closure (subset_univ _) hh).subset
    subset_closure)

end
end ZilberPink.Legendre.Reciprocal
