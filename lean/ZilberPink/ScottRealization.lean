import ZilberPink.ScottAdjoint
import ZilberPink.ScottLine

/-!
# Existence of the arithmetic adjoint from ordinary monodromy data
-/

namespace ZilberPink.Coordinates.AffineLine

theorem exists_arithmeticAdjoint_of_index {P : Finset ℂ} {x : Space P} {r : ℕ}
    (hP : ∀ t ∈ P, IsAlgebraic ℚ t) (hx : IsAlgebraic ℚ (planePoint x).val)
    (V : Variation (model P) r)
    (hi : Scott.Irreducible (V.piMatrices ((model P).point x))) (hr : 0 < rigidityIndex V x) :
    ∃ D : V.MonodromySplit (smooth P) x, HasAdjoint hP hx D :=
  exists_arithmeticAdjoint_of_finiteTrace hP hx (finite_traceOrbit_of_index hP hx V hi hr)

theorem exists_arithmeticAdjoint_rank_two {x : Space Fricke.points}
    (hx : IsAlgebraic ℚ (planePoint x).val) (V : Variation (model Fricke.points) 2) :
    ∃ D : V.MonodromySplit (smooth Fricke.points) x, HasAdjoint algebraic_zero_one hx D :=
  exists_arithmeticAdjoint_of_finiteTrace _ hx (finite_traceOrbit_rank_two hx V)

end ZilberPink.Coordinates.AffineLine
