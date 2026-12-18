import Mathlib.Logic.Equiv.Fin.Basic
import ZilberPink.RegularRelations
import ZilberPink.TupleSpecialization

/-!
# Coordinates for a base point and a moving frame

Place the base coordinates first, followed by the matrix entries
in row order. Both projections are polynomial over the rationals.
-/

namespace ZilberPink.Coordinates.FrameTuple

variable {n r : ℕ}

/-- Join the base tuple and the entries of a square matrix. -/
def pack (w : Vec n) (A : Mat r) : Vec (n + r * r) :=
  Fin.append w (fun k => A (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)

/-- Project onto the first block of coordinates. -/
def base (n r : ℕ) (z : Vec (n + r * r)) : Vec n :=
  fun i => z (Fin.castAdd (r * r) i)

/-- Read the second block of coordinates as a matrix. -/
def matrix (n r : ℕ) (z : Vec (n + r * r)) : Mat r :=
  fun i j => z (Fin.natAdd n (finProdFinEquiv (i, j)))

@[simp] theorem base_pack (w : Vec n) (A : Mat r) : base n r (pack w A) = w := by
  funext i
  simp only [base, pack, Fin.append_left]

@[simp] theorem matrix_pack (w : Vec n) (A : Mat r) : matrix n r (pack w A) = A := by
  ext i j
  simp only [matrix, pack, Fin.append_right, Equiv.symm_apply_apply]

@[simp] theorem pack_base_matrix (z : Vec (n + r * r)) :
    pack (base n r z) (matrix n r z) = z := by
  funext k
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · simp only [pack, Fin.append_left, base]
  · simp only [pack, Fin.append_right, matrix, Prod.mk.eta, Equiv.apply_symm_apply]

theorem analytic_pack {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {w : E → Vec n} {A : E → Mat r} {x : E}
    (hw : AnalyticAt ℂ w x) (hA : ∀ i j, AnalyticAt ℂ (fun t => A t i j) x) :
    AnalyticAt ℂ (fun t => pack (w t) (A t)) x := by
  apply analyticAt_pi_iff.mpr
  intro k
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · simp only [pack, Fin.append_left]
    exact analyticAt_pi_iff.mp hw i
  · simp only [pack, Fin.append_right]
    exact hA _ _

theorem analytic_base (n r : ℕ) (x : Vec (n + r * r)) : AnalyticAt ℂ (base n r) x :=
  analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mp analyticAt_id (Fin.castAdd (r * r) i)

theorem analytic_matrix (n r : ℕ) (x : Vec (n + r * r)) (i j : Fin r) :
    AnalyticAt ℂ (fun z => matrix n r z i j) x :=
  analyticAt_pi_iff.mp analyticAt_id (Fin.natAdd n (finProdFinEquiv (i, j)))

theorem regular_base (n r : ℕ) {d : ℕ} (g : Vec d → Vec (n + r * r)) (i : Fin n) :
    RegularOverAlgebraics g (fun t => base n r (g t) i) := by
  simpa only [base, MvPolynomial.eval₂_X] using
    RegularOverAlgebraics.polynomial (z := g) (MvPolynomial.X (Fin.castAdd (r * r) i))

theorem regular_matrix (n r : ℕ) {d : ℕ} (g : Vec d → Vec (n + r * r)) (i j : Fin r) :
    RegularOverAlgebraics g (fun t => matrix n r (g t) i j) := by
  simpa only [matrix, MvPolynomial.eval₂_X] using
    RegularOverAlgebraics.polynomial (z := g) (MvPolynomial.X (Fin.natAdd n (finProdFinEquiv (i, j))))

theorem specializes_base {x y : Vec (n + r * r)} (h : Specialization.Specializes x y) :
    Specialization.Specializes (base n r x) (base n r y) := by
  intro p hp
  have hh := h (MvPolynomial.rename (Fin.castAdd (r * r)) p)
  rw [MvPolynomial.eval₂_rename, MvPolynomial.eval₂_rename] at hh
  exact hh hp

end ZilberPink.Coordinates.FrameTuple
