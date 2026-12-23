import ZilberPink.CuspSymmetryCommute
import ZilberPink.DetectorTransport

/-!
# Uniform boundedness of integral Hodge isometries in the original lattice
-/

/-!
## Bounded rows for scaled Weil images of the adapted basis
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

def scale (b : Basis (Fin r) ℂ (Vec r)) (f : Fin r → ℝ) : Mat r :=
  diagonal (fun i => (f i : ℂ)⁻¹) * rows b

def images (b : Basis (Fin r) ℂ (Vec r)) (f : Fin r → ℝ) (w : ℤ) (a : Fin r → ℤ)
    (B : Mat r) : Mat r := scale b f * (torusOperator w a B Complex.I).transpose

theorem images_det (hB : Polarized w a Q B) (hf : ∏ i, f i = 1) :
    (images b f w a B).det = (rows b).det * (torusOperator w a 1 Complex.I).det := by
  have hh : (∏ i, (f i : ℂ)) = 1 := by exact_mod_cast hf
  rw [images,scale,det_mul,det_transpose,det_mul,det_diagonal,Finset.prod_inv_distrib,hh,inv_one,one_mul]
  congr 1
  unfold torusOperator
  simp only [inv_one,one_mul,mul_one,det_mul,det_nonsing_inv,Ring.inverse_eq_inv]
  rw [mul_right_comm B.det,mul_inv_cancel₀ hB.basis,one_mul]

theorem images_ne (hB : Polarized w a Q B) :
    (rows b).det * (torusOperator w a 1 Complex.I).det ≠ 0 := by
  have h := nonzero b hB
  rw [weilForm,det_mul,← mul_assoc] at h
  exact mul_ne_zero (rows_det b) (right_ne_zero_of_mul h)

theorem images_apply (i j : Fin r) :
    images b f w a B i j = (f i:ℂ)⁻¹ * (torusOperator w a B Complex.I).mulVec (b i) j := by
  rw [images,scale,mul_assoc,diagonal_mul]
  congr 1
  exact dotProduct_comm _ _

theorem images_bound (hA : 0 ≤ A) (hf : ∀ i, 0 < f i)
    (ha : ∀ i, ‖(torusOperator w a B Complex.I).mulVec (b i)‖ ≤ A*f i) :
    ‖images b f w a B‖ ≤ A := by
  refine (pi_norm_le_iff_of_nonneg hA).mpr fun i => (pi_norm_le_iff_of_nonneg hA).mpr fun j => ?_
  rw [images_apply,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hf i),inv_mul_eq_div]
  exact (div_le_iff₀ (hf i)).mpr ((norm_le_pi_norm _ j).trans (ha i))

end
end ZilberPink.Coordinates.CuspSymmetry

/-!
## A two-sided bound by inverse matrices with constant determinants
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

/-!
## The scaled matrix entries are rational pairings divided by two height factors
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

/-!
## Quantization of both arguments of the form for a Hodge isometry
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

/-! ## The integral bound -/

namespace ZilberPink.Coordinates.CuspSymmetry

open Function Set Filter
open scoped Topology
noncomputable section

open Matrix Module WeightDescent DiskMetric WeightEstimate UniformClass PeriodSymmetry
open scoped Matrix.Norms.Elementwise
variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {B : Mat r} {e : RationalChange r} {b : Basis (Fin r) ℂ (Vec r)}
    {f : Fin r → ℝ} {A C : ℝ}

theorem bound (w : ℤ) (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ)
    (hb : ∀ i, Integral (b i)) (hA : 0 ≤ A) (hC : 0 ≤ C) :
    ∃ L : ℝ, ∀ (B : Mat r) (f : Fin r → ℝ), Polarized w a Q B → (∀ i, 0 < f i) → (∏ i, f i) = 1 →
      (∀ i, ‖(torusOperator w a B Complex.I).mulVec (b i)‖ ≤ A*f i) →
      (∀ i, sq w a Q B (b i) ≤ C*f i) →
      ∀ e ∈ integralFlagTransports a Q Q B B, ‖e.l‖ ≤ L := by
  obtain ⟨L,hL,h⟩ := probe_bound (w := w) (a := a) Q hb hC
  let P := (Q.map (algebraMap ℚ ℂ)).transpose.mulVecLin.toContinuousLinearMap
  obtain ⟨K,hK⟩ := two_inverses (r := r) ((rows b).det * (weilForm w a Q 1).det)
    ((rows b).det * (torusOperator w a 1 Complex.I).det) (‖P‖*A) A L hL
  refine ⟨K,fun B f hB hf hd ha hc e he => hK _ _ _ (det_gram b f hB hd) (nonzero b hB)
    (images_det hB hd) (images_ne hB) (gram_bound hB (fun i => (hb i).real) hf hA ha)
    (images_bound hA hf ha) (h B f hB hf hc e he)⟩

end
end ZilberPink.Coordinates.CuspSymmetry
