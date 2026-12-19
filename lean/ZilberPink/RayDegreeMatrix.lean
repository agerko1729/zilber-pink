import ZilberPink.RayDegreeSums

/-!
# Matrix polynomials including determinants and adjugates
-/

namespace ZilberPink.Coordinates.JointCusp.RayDegree

open Function Set Filter
open scoped Topology
noncomputable section

variable {k d r : ℕ} {R : ℝ}

abbrev MExpr (k d r : ℕ) := Args k d → (Fin k → ℝ) → Mat r

def PolyMat (F : MExpr k d r) (R : ℝ) := ∀ i j, Polynomial (fun x Y => F x Y i j) R

namespace PolyMat
variable {F G : MExpr k d r}

theorem const (A : Mat r) : PolyMat (k := k) (d := d) (fun _ _ => A) R :=
  fun i j => Polynomial.const (A i j)

theorem mul (h : PolyMat F R) (g : PolyMat G R) : PolyMat (fun x Y => F x Y * G x Y) R :=
  fun i j => Polynomial.sum (S := Finset.univ) fun l _ => (h i l).mul (g l j)

theorem det (h : PolyMat F R) : Polynomial (fun x Y => (F x Y).det) R := by
  simp_rw [Matrix.det_apply']
  apply Polynomial.sum
  intro σ _
  exact (Polynomial.const _).mul (Polynomial.prod (S := Finset.univ) fun i _ => h (σ i) i)

theorem adjugate (h : PolyMat F R) : PolyMat (fun x Y => (F x Y).adjugate) R := by
  intro i j
  simp_rw [Matrix.adjugate_apply]
  apply det
  intro p q
  simp_rw [Matrix.updateRow_apply]
  split
  · exact Polynomial.const _
  exact h p q

theorem smul {f : Expr k d} (h : PolyMat F R) (g : Polynomial f R) :
    PolyMat (fun x Y => f x Y • F x Y) R :=
  fun i j => g.mul (h i j)

end PolyMat
end
end ZilberPink.Coordinates.JointCusp.RayDegree
