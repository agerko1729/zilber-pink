import ZilberPink.EllipticFactorIntersection
import ZilberPink.EllipticFactorProjection

/-!
# Orbit dimension equals the number of nonquadratic projective classes
-/

namespace ZilberPink.Legendre.Factors

open Coordinates UpperCharts
noncomputable section

variable {r : ℕ} {I : Type} [Finite I] {a : Fin r → ℤ} {H : Mat r} {u : I → ℂ}

theorem Decomposition.orbit_rank (P : Decomposition a H u) :
    Filtered.rank (parabolicSpace a H) P.J = (classes u).ncard := by
  rw [P.finrank_directions]
  exact congrArg (fun n : ℕ => (n:ℤ)) (P.intersects.finrank _ _ P.active fun i _ j hj =>
    (same_class_iff u i j).trans (P.related_iff i j hj))

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {x : X}

theorem Decomposition.pointOrbitRank (P : Decomposition V.label (V.H x x) u) (hw : V.weight = 1) :
    V.pointOrbitRank x = (classes u).ncard := by
  unfold Variation.pointOrbitRank Variation.pointLieSpace
  simp only [hw]
  exact P.orbit_rank

end
end ZilberPink.Legendre.Factors
