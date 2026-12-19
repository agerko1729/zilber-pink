import ZilberPink.CuspSymmetryBound

/-!
# Finite lists of tuples of uniformly bounded integral matrices
-/

namespace ZilberPink.Coordinates.CuspSymmetry

open Function Set Filter
open scoped Topology
noncomputable section

open Matrix Module WeightDescent DiskMetric WeightEstimate UniformClass PeriodSymmetry
open scoped Matrix.Norms.Elementwise
variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {B : Mat r} {e : RationalChange r} {b : Basis (Fin r) ℂ (Vec r)}
    {f : Fin r → ℝ} {A C : ℝ}

theorem finite_rationalChange (K : ℝ) :
    {e : RationalChange r | e.integral ∧ ‖e.l‖ ≤ K}.Finite := by
  let S := {v : Vec r | Integral v ∧ ‖v‖ ≤ K}
  have hS : S.Finite := MetricCompact.finite_integral_norm_le K
  have hi : Injective (fun e : RationalChange r => (fun i : Fin r => e.l i)) :=
    fun _ _ h => RationalChange.eq_of_left_eq h
  refine ((Set.Finite.pi' (fun _ : Fin r => hS)).preimage hi.injOn).subset ?_
  exact fun e he i => ⟨he.1.1 i,(norm_le_pi_norm e.l i).trans he.2⟩

theorem finite_tuples (c : ℕ) (K : ℝ) :
    {e : Fin c → RationalChange r | ∀ i, (e i).integral ∧ ‖(e i).l‖ ≤ K}.Finite :=
  Set.Finite.pi' fun _ => finite_rationalChange K

end
end ZilberPink.Coordinates.CuspSymmetry
