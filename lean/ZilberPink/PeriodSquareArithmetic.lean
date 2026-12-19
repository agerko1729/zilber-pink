import ZilberPink.LegendreAutDescent
import ZilberPink.ArithmeticDensity
import ZilberPink.MTPullbackRanks

/-!
# A curve containing infinitely many simultaneous exceptional periods is arithmetic
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates AffineLine

namespace PeriodSquare

def simultaneous : Set Plane :=
  {z | coord z.fst ∈ exceptional ∧ coord z.snd ∈ exceptional}

theorem rank_zero_iff (z : Plane) : pair.pointOrbitRank z = 0 ↔ z ∈ simultaneous :=
  (A.variation.directSum_zero_iff B.variation rfl z).trans (and_congr (A.rank_zero z) (B.rank_zero z))

theorem algebraicPoint {z : Plane} (hz : z ∈ simultaneous) : M.AlgebraicPoint z := by
  have h (u : Space twice) (hu : coord u ∈ exceptional) (i : Fin 2) : IsAlgebraic ℚ (L.rep u i) := by
    fin_cases i
    · exact isAlgebraic_one
    · exact exceptional_algebraic hu
  refine ⟨1,one_ne_zero,fun i => ?_⟩
  rw [one_mul]
  exact (h _ hz.1 _).mul (h _ hz.2 _)

theorem defined_of_infinite {C : Subvariety Plane} (hd : sdim C ≤ 1)
    (hi : ((C : Set Plane) ∩ simultaneous).Infinite) : Chow.DefinedOverAlgebraics M.chow C := by
  let S := (C : Set Plane) ∩ simultaneous
  have hh : closure S ⊆ C := closure_minimal inter_subset_left C.isClosed
  have he : closure S = C := by
    refine subset_antisymm hh ?_
    by_contra h
    exact hi ((M.finite_proper_curve hd isClosed_closure hh h).subset subset_closure)
  rw [← he]
  exact stable_plane.closure_defined_of_algebraicPoint (fun _ h => algebraicPoint h.2)

/-- An arithmetic finiteness statement for pairs of elliptic periods.
The orbit condition excludes curves with a generic relation. -/
def ArithmeticCurves : Prop :=
  ∀ C : Subvariety Plane, sdim C ≤ 1 → pair.data.a C = 2 → Chow.DefinedOverAlgebraics M.chow C →
    ((C : Set Plane) ∩ simultaneous).Finite

theorem ArithmeticCurves.finite (h : ArithmeticCurves) {C : Subvariety Plane} (hd : sdim C ≤ 1)
    (ha : pair.data.a C = 2) : ((C : Set Plane) ∩ simultaneous).Finite := by
  by_contra hi
  exact hi (h C hd ha (defined_of_infinite hd hi))

end PeriodSquare
end
end ZilberPink.Legendre
