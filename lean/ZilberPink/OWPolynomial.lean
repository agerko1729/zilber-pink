import ZilberPink.OWWedge
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Polynomial wedge tests

Any polynomial coordinate list yields determinant polynomials.
A homogeneous list of degree d yields homogeneous tests of
degree ld for a selection of length l.
-/

namespace ZilberPink.OrbitDescent

open MvPolynomial

variable {I J S R K : Type*} [CommRing R] {l : ℕ}

theorem eval₂_wedge [CommRing K] (f : R →+* K) (x : S → K)
    (z : I → J → MvPolynomial S R) (p : Fin l → I) :
    (fun t => eval₂ f x (wedge z p t)) = wedge (fun i j => eval₂ f x (z i j)) p :=
  map_wedge (eval₂Hom f x) z p

theorem wedge_isHomogeneous (z : I → J → MvPolynomial S R)
    {d : ℕ} (hz : ∀ i j, (z i j).IsHomogeneous d) (p : Fin l → I) (t : Fin l → J) :
    (wedge z p t).IsHomogeneous (l*d) := by
  classical
  rw [wedge, Matrix.det_apply]
  apply IsHomogeneous.sum
  intro s _
  have h : (∏ i, z (p i) (t (s i))).IsHomogeneous (l*d) := by
    simpa using IsHomogeneous.prod Finset.univ (fun i => z (p i) (t (s i)))
      (fun _ => d) (fun i _ => hz _ _)
  rcases Int.units_eq_one_or (Equiv.Perm.sign s) with he | he
  · simpa [he] using h
  · simpa [he, Units.smul_def] using h.neg

end ZilberPink.OrbitDescent
