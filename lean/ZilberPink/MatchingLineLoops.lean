import ZilberPink.MatchingLinePrincipal
import ZilberPink.AAGCurveBasepoint
import ZilberPink.ZTBasis

/-!
# Fundamental group surjectivity for the regular model of the line
-/

namespace ZilberPink.PathCover.AffineSlice

open Coordinates PolynomialOpen AffinePrincipal Set Function
noncomputable section
variable {d : ℕ} {p : Poly d} (L : AffineSlice p)

theorem loops_parametrization (hp : p ≠ 0) (x : (model L.equation).Points) :
    Surjective (FundamentalGroup.map L.regular_parametrization.onPoints x) := by
  let B := obj L.equation L.equation_ne
  let A := obj p hp
  let e := (points L.equation).symm.trans L.punctures
  let j : C(B.M.Points,punctured L.P) := ⟨e,e.continuous⟩
  let h : C(AffinePrincipal.region p,A.M.Points) := ⟨points p,(points p).continuous⟩
  have he : L.regular_parametrization.onPoints = h.comp (L.inc.comp j) := rfl
  rw [he]
  have hj : Surjective (FundamentalGroup.map j x) :=
    (bijective_loops (TraceBound.base_hasBasis B.smooth) (hasBasis_of_isOpen (isOpen_punctured L.P)) e _).2
  letI := pathConnected_punctured L.P
  have hi := surjective_change_point L.inc (PathConnectedSpace.somePath L.w (j x)) L.loops
  have hh : Surjective (FundamentalGroup.map h (L.inc (j x))) :=
    (bijective_loops (hasBasis_of_isOpen (isOpen_ne_fun p.continuous_eval continuous_const))
      (TraceBound.base_hasBasis A.smooth) (points p) _).2
  exact surjective_comp hh (surjective_comp hi hj)

end
end ZilberPink.PathCover.AffineSlice
