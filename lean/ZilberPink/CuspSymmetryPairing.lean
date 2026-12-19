import ZilberPink.CuspSymmetryProbe
import ZilberPink.DetectorTransport

/-!
# Quantization of both arguments of the form for a Hodge isometry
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

theorem probe_bound (Q : Matrix (Fin r) (Fin r) ℚ) (hb : ∀ i, Integral (b i))
    (hC : 0 ≤ C) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (B : Mat r) (f : Fin r → ℝ), Polarized w a Q B → (∀ i, 0 < f i) →
      (∀ i, sq w a Q B (b i) ≤ C*f i) → ∀ e ∈ integralFlagTransports a Q Q B B,
      ‖UniformClass.gram b f w a Q B * e.l * (images b f w a B).transpose‖ ≤ L := by
  obtain ⟨M,hM,hm⟩ := linear_of_square Q
  have hL : 0 ≤ M*C*C := by positivity
  refine ⟨M*C*C,hL,fun B f hB hf hc e he => ?_⟩
  refine (pi_norm_le_iff_of_nonneg hL).mpr fun i => (pi_norm_le_iff_of_nonneg hL).mpr fun j => ?_
  rw [probe_entry hB he.2.2,norm_mul,norm_mul,norm_zpow,norm_neg,norm_one,_root_.one_zpow,one_mul,
    norm_inv,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos (hf i),abs_of_pos (hf j),inv_mul_eq_div]
  apply (div_le_iff₀ (mul_pos (hf i) (hf j))).mpr
  let v := e.l.mulVec (b j)
  have hv : Integral v := Tensor.IntegralVec.mulVec (hb j) he.1.1
  have hl : sq w a Q B v ≤ C*f j :=
    (quadratic_weilForm_transport hB hB he _).le.trans (hc j)
  exact ((hm _ _ hv (hb i)).trans (mul_le_mul_of_nonneg_left
    ((pairing_bound hB v (hb i).real).trans
      (mul_le_mul hl (hc i) (DiskMetric.sq_nonneg hB _) (mul_nonneg hC (hf j).le))) hM.le)).trans_eq (by ring)

end
end ZilberPink.Coordinates.CuspSymmetry
