import ZilberPink.RayDegreePhase

/-!
# The analytic frame twisted by commuting unipotent monodromies
-/

namespace ZilberPink.Coordinates.JointCusp.RayDegree

open Function Set Filter
open scoped Topology
noncomputable section

open Matrix NormedSpace
open scoped Matrix.Norms.Elementwise
variable {k d r : ℕ} {R : ℝ}
  {N : Fin k → Mat r} (hc : ∀ i j, Commute (N i) (N j)) (hn : ∀ i, IsNilpotent (N i))

def orbit (N : Fin k → Mat r) (F : Vec k × Vec d → Mat r) : MExpr k d r :=
  fun x Y => action N (Z x Y) * F x.1

include hc hn

theorem poly_action : PolyMat (d := d) (fun x Y => action N (Z x Y)) R := by
  have h (S : Finset (Fin k)) :
      PolyMat (d := d) (fun x Y => exp (∑ j ∈ S, Z x Y j • N j)) R := by
    induction S using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty,exp_zero] using PolyMat.const 1
    | insert i S hi ih =>
      simp only [action_insert hc hi]
      exact (poly_phase (N i) (hn i) (poly_Z i)).mul ih
  exact h Finset.univ

theorem poly_orbit {F : Vec k × Vec d → Mat r} (h : ∀ i j, AnalyticAt ℝ (fun t => F t i j) 0) :
    PolyMat (orbit N F) R := by
  refine (poly_action hc hn).mul (G := fun x _ => F x.1) ?_
  exact fun i j => Polynomial.coeff fun x _ => (h i j).comp_of_eq analyticAt_fst rfl
end
end ZilberPink.Coordinates.JointCusp.RayDegree
