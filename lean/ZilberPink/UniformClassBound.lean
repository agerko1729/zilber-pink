import ZilberPink.UniformClassDiscrete
import ZilberPink.UniformClassGram
import ZilberPink.UniformClassCompact

/-!
# A uniform bound for integral middle classes

The scaled rows of the Hodge form are bounded by the Weil column
estimate. Pairing discreteness and Cauchy–Schwarz bound their values
on an integral Hodge class. The determinant is fixed because the
scaling factors have product one.
-/

namespace ZilberPink.Coordinates.UniformClass

open Matrix Module WeightDescent DiskMetric WeightEstimate
open scoped Matrix.Norms.Elementwise
noncomputable section

variable {r : ℕ} {w p : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {B : Mat r} {b : Basis (Fin r) ℂ (Vec r)} {f : Fin r → ℝ} {A C K : ℝ}

private theorem rescale {x : ℂ} {s : ℝ} (hs : 0 < s) (hx : ‖x‖ ≤ C*s) :
    ‖(s:ℂ)⁻¹*x‖ ≤ C := by
  rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs,inv_mul_eq_div]
  exact (div_le_iff₀ hs).mpr hx

theorem gram_bound (hB : Polarized w a Q B) (hr : ∀ i, star (b i) = b i) (hf : ∀ i, 0 < f i)
    (hA : 0 ≤ A) (ha : ∀ i, ‖(torusOperator w a B Complex.I).mulVec (b i)‖ ≤ A*f i) :
    ‖gram b f w a Q B‖ ≤ ‖(Q.map (algebraMap ℚ ℂ)).transpose.mulVecLin.toContinuousLinearMap‖*A := by
  let P := (Q.map (algebraMap ℚ ℂ)).transpose.mulVecLin.toContinuousLinearMap
  have hp : 0 ≤ ‖P‖*A := mul_nonneg (norm_nonneg _) hA
  refine (pi_norm_le_iff_of_nonneg hp).mpr fun i => (pi_norm_le_iff_of_nonneg hp).mpr fun j => ?_
  rw [entry b f hB hr]
  apply rescale (hf i)
  rw [norm_star,weilForm,← mulVec_mulVec,mul_assoc]
  let u := (torusOperator w a B Complex.I).mulVec (b i)
  exact (norm_le_pi_norm (P u) j).trans ((P.le_opNorm _).trans (mul_le_mul_of_nonneg_left (ha i) (norm_nonneg _)))

theorem bound (hw : w = 2*p) (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ)
    (hb : ∀ i, Integral (b i)) (hA : 0 ≤ A) (hC : 0 ≤ C) (K : ℝ) :
    ∃ L : ℝ, ∀ (B : Mat r) (f : Fin r → ℝ), Polarized w a Q B → (∀ i, 0 < f i) → (∏ i, f i) = 1 →
      (∀ i, ‖(torusOperator w a B Complex.I).mulVec (b i)‖ ≤ A*f i) →
      (∀ i, sq w a Q B (b i) ≤ C*f i) →
      ∀ u, Integral u → u ∈ step a B p → (pairing Q u u).re ≤ K → ‖u‖ ≤ L := by
  obtain ⟨M,hM,hm⟩ := linear_of_square Q
  let P := (Q.map (algebraMap ℚ ℂ)).transpose.mulVecLin.toContinuousLinearMap
  obtain ⟨L,hL⟩ := inversion (r := r) ((rows b).det * (weilForm w a Q 1).det) (‖P‖*A) (M * |K| * C)
  refine ⟨L,fun B f hB hf hd ha hc u hu hu' hk => ?_⟩
  refine hL _ (det_gram b f hB hd) (nonzero b hB) (gram_bound hB (fun i => (hb i).real) hf hA ha) u ?_
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  rw [on_class b f hB hw hu.real hu']
  apply rescale (hf i)
  have hs : sq w a Q B u ≤ |K| := by rw [sq_middle hB hw hu.real hu']; exact hk.trans (le_abs_self _)
  have hq := (pairing_bound hB u (hb i).real).trans (mul_le_mul hs (hc i) (DiskMetric.sq_nonneg hB _) (abs_nonneg _))
  rw [mul_assoc,mul_assoc]
  exact (hm _ _ hu (hb i)).trans (mul_le_mul_of_nonneg_left hq hM.le)

end
end ZilberPink.Coordinates.UniformClass
