import ZilberPink.StepFrameNumerator
import ZilberPink.RayDegreeOrbit

/-!
# Polynomial expansions for the mixed frames and Hodge operators
-/

namespace ZilberPink.Coordinates.JointCusp.StepFrame

open Function Set Filter
open scoped Topology
noncomputable section

open Matrix SplitAnalytic
variable {r : ℕ} {w : ℤ} (a : Fin r → ℤ) (τ : Equiv.Perm (Fin r)) (p : ℤ) (L : Mat r)

open RayDegree
variable {k d : ℕ} {R : ℝ} {F : MExpr k d r} (h : PolyMat F R)
include h

theorem poly_matrix : PolyMat (fun x Y => matrix a τ p (F x Y)) R := by
  intro i j
  by_cases hj : p ≤ a j
  · simpa only [matrix,if_pos hj] using h i j
  simpa only [matrix,if_neg hj] using (h i (τ j)).conjugate

theorem poly_dets (S : Finset ℤ) :
    RayDegree.Polynomial (fun x Y => ∏ q ∈ S, (matrix a τ q (F x Y)).det^2) R :=
  RayDegree.Polynomial.prod fun p _ => (poly_matrix a τ p h).det.pow 2

theorem poly_denominator : RayDegree.Polynomial (fun x Y => denominator a τ (F x Y)) R :=
  poly_dets a τ h _

theorem poly_projected : PolyMat (fun x Y => projected a τ p (F x Y)) R := by
  have hp := poly_matrix a τ p h
  exact ((hp.mul (PolyMat.const (select a p))).mul hp.adjugate).smul
    ((poly_dets a τ h _).mul hp.det)

theorem poly_numerator (s : ℤ → ℂ) : PolyMat (fun x Y => numerator a τ (F x Y) s) R :=
  fun i j => RayDegree.Polynomial.sum (S := Finset.univ.image a) fun q _ =>
    (RayDegree.Polynomial.const (s q)).mul ((poly_projected a τ q h i j).sub (poly_projected a τ (q+1) h i j))
end
end ZilberPink.Coordinates.JointCusp.StepFrame
