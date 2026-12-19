import ZilberPink.CuspSymmetryRows

/-!
# The scaled matrix entries are rational pairings divided by two height factors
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

theorem probe_entry (hB : Polarized w a Q B) (he : Fixes a B e) (i j : Fin r) :
    (UniformClass.gram b f w a Q B * e.l * (images b f w a B).transpose) i j =
      (-1:ℂ)^w * ((f i:ℂ)*(f j:ℂ))⁻¹ * pairing Q (e.l.mulVec (b j)) (b i) := by
  let W := torusOperator w a B Complex.I
  let P := (Q.map (algebraMap ℚ ℂ)).transpose
  let D := diagonal (fun i => (f i : ℂ)⁻¹)
  let R := rows b
  have hk : W * e.l * W = (-1:ℂ)^w • e.l := by
    rw [(commute_weil hB he).eq,mul_assoc,weil_sq hB,Matrix.mul_smul,mul_one]
  have h : UniformClass.gram b f w a Q B * e.l * (images b f w a B).transpose =
      (-1:ℂ)^w • (D * (R * (P * (e.l * R.transpose))) * D) := by
    calc
      _ = (D * R * P) * (W * e.l * W) * (R.transpose * D) := by
        simp only [UniformClass.gram,weilForm,images,scale,transpose_mul,transpose_transpose,diagonal_transpose,D,R,P,W,mul_assoc]
      _ = _ := by rw [hk];simp only [Matrix.smul_mul,Matrix.mul_smul,mul_assoc]
  have hp : (R * (P * (e.l * R.transpose))) i j = pairing Q (e.l.mulVec (b j)) (b i) := by
    change dotProduct (b i) (P.mulVec (e.l.mulVec (b j))) = _
    rw [dotProduct_transpose_mulVec,← pairing_eq_dotProduct]
  rw [h,Matrix.smul_apply,smul_eq_mul,mul_diagonal,diagonal_mul,hp,_root_.mul_inv_rev]
  ring

end
end ZilberPink.Coordinates.CuspSymmetry
