import ZilberPink.StripOperatorProbe

/-!
# A single polynomial controls each tested column after clearing denominators
-/

namespace ZilberPink.Coordinates.JointCusp.StripOperator

open Function Set Filter
open scoped Topology
noncomputable section

open Matrix StepFrame RayDegree WeightEstimate
open scoped Matrix.Norms.Elementwise
variable {k d r : ℕ}

variable {w : ℤ} {a : Fin r → ℤ} {τ : Equiv.Perm (Fin r)} {F : Vec k × Vec d → Mat r} {N : Fin k → Mat r}

def scalar (w : ℤ) (a : Fin r → ℤ) (τ : Equiv.Perm (Fin r)) (q : Bool) (N : Fin k → Mat r)
    (F : Vec k × Vec d → Mat r) (v : Vec r) (i : Fin r) : Expr k d :=
  fun x Y => (probe w a τ q (orbit N F x Y) N (Z x Y)).mulVec v i

theorem poly_offset {R : ℝ} (q : Bool) : PolyMat (d := d) (fun x Y => offset q N (Z x Y)) R := by
  cases q
  · intro i j
    simp only [offset,Bool.false_eq_true,if_false,generator,Matrix.sum_apply]
    exact RayDegree.Polynomial.sum (S := Finset.univ) fun t _ => (poly_Z t).mul
      (RayDegree.Polynomial.const (N t i j))
  exact PolyMat.const 0

theorem poly_scalar {H : Vec k × Vec d → Mat r} (hn : Logs N) (hF : Unwinds a H N F)
    (q : Bool) (v : Vec r) (i : Fin r) (R : ℝ) : RayDegree.Polynomial (scalar w a τ q N F v i) R := by
  have he : PolyMat (orbit N F) R := poly_orbit hn.commute hn.nilp fun l j =>
    (analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hF.analytic l) j).restrictScalars
  have ha := poly_numerator a τ he (eigen w q)
  have hb := (poly_offset (N := N) q).smul (poly_denominator a τ he)
  exact RayDegree.Polynomial.sum (S := Finset.univ) fun j _ =>
    ((ha i j).sub (hb i j)).mul (RayDegree.Polynomial.const (v j))
end
end ZilberPink.Coordinates.JointCusp.StripOperator
