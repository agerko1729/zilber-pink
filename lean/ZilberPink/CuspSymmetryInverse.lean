import ZilberPink.CuspSymmetryRows

/-!
# A two-sided bound by inverse matrices with constant determinants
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

theorem two_inverses (d t : ℂ) (A C L : ℝ) (hL : 0 ≤ L) :
    ∃ K : ℝ, ∀ G T X : Mat r, G.det = d → d ≠ 0 → T.det = t → t ≠ 0 →
      ‖G‖ ≤ A → ‖T‖ ≤ C → ‖G * X * T.transpose‖ ≤ L → ‖X‖ ≤ K := by
  obtain ⟨H,hH⟩ := inversion (r := r) d A L
  obtain ⟨K,hK⟩ := inversion (r := r) t C |H|
  refine ⟨|K|,fun G T X hd hd' ht ht' ha hc h => ?_⟩
  rw [mul_assoc] at h
  have hm (j : Fin r) : ‖(X * T.transpose).transpose j‖ ≤ H := by
    refine hH G hd hd' ha _ ((pi_norm_le_iff_of_nonneg hL).mpr fun i => ?_)
    exact (norm_le_pi_norm ((G * (X * T.transpose)) i) j).trans
      ((norm_le_pi_norm (G * (X * T.transpose)) i).trans h)
  refine (pi_norm_le_iff_of_nonneg (abs_nonneg K)).mpr fun i => (hK T ht ht' hc (X i) ?_).trans (le_abs_self _)
  refine (pi_norm_le_iff_of_nonneg (abs_nonneg H)).mpr fun j => ?_
  rw [mulVec,dotProduct_comm]
  exact (norm_le_pi_norm ((X * T.transpose).transpose j) i).trans ((hm j).trans (le_abs_self _))

end
end ZilberPink.Coordinates.CuspSymmetry
