import ZilberPink.UniformClassBound
import ZilberPink.PeriodSymmetryGroup
import ZilberPink.ACLFlag
import ZilberPink.HodgeGrading
import ZilberPink.PointCentralizer
import ZilberPink.TorusCircle

/-!
# A Hodge stabilizer commutes with the Weil operator and the grading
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

theorem commute_grade (hB : Polarized w a Q B) (he : Fixes a B e) :
    Commute (grade w a B) e.l :=
  (e.act_eq_self_iff_commute _).mp (e.act_grade w hB.basis hB.basis (e.piece_image_of_step hB hB he))

theorem commute_weil (hB : Polarized w a Q B) (he : Fixes a B e) :
    Commute (torusOperator w a B Complex.I) e.l := by
  apply intertwine_torusOperator hB hB _ he
  ext i j
  obtain ⟨q,hq⟩ := e.l_rat i j
  simp [← hq]

theorem weil_sq (hB : Polarized w a Q B) :
    torusOperator w a B Complex.I * torusOperator w a B Complex.I = (-1 : ℂ)^w • (1 : Mat r) := by
  rw [← torusOperator_mul w a B hB.basis,Complex.I_mul_I]
  simpa using torusOperator_real w a B hB.basis (-1) (by simp)

end
end ZilberPink.Coordinates.CuspSymmetry
