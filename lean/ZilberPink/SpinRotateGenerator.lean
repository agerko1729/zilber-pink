import ZilberPink.SpinRotateCayley
import ZilberPink.SpinRotateConic
import ZilberPink.WeilHarmonicConjugation

/-! The imaginary Hodge grading gives a real infinitesimal rotation. -/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Coordinates Set Function Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace Rotation

variable {a : Fin 3 → ℤ} {Q : Square 3 ℚ} {B : Mat 3}
local notation "ι" => algebraMap ℚ ℂ

def generator (a : Fin 3 → ℤ) (B : Mat 3) (t : ℝ) : Mat 3 :=
  ((t : ℂ) * Complex.I) • grade 0 a B

theorem generator_real (hB : Polarized 0 a Q B) (t : ℝ) :
    (generator a B t).map (starRingEnd ℂ) = generator a B t := by
  have he : (grade 0 a B).map (starRingEnd ℂ) = - grade 0 a B := WeilHarmonic.grade_conj hB
  ext i j
  have h : (starRingEnd ℂ) (grade 0 a B i j) = -grade 0 a B i j := congrFun (congrFun he i) j
  simp [generator,h]

theorem generator_skew (hB : Polarized 0 a Q B) (t : ℝ) :
    (generator a B t).transpose * Q.map ι = -(Q.map ι * generator a B t) := by
  let D := diagonal (fun j => ((2*a j-0:ℤ) : ℂ))
  have h : D.transpose * gram Q B = -(gram Q B * D) := by
    ext i j
    simp only [D,diagonal_transpose,diagonal_mul,Matrix.neg_apply,mul_diagonal]
    by_cases he : a i + a j = 0
    · rw [show a i = - a j by omega]
      push_cast
      ring
    · rw [gram_zero hB he,mul_zero,zero_mul,neg_zero]
  have hu := isUnit_iff_ne_zero.mpr hB.basis
  have hd : (grade 0 a B).transpose * Q.map ι = -(Q.map ι * grade 0 a B) := by
    change (B*D*B⁻¹).transpose * Q.map ι = -(Q.map ι * (B*D*B⁻¹))
    have h' := congrArg (fun Z : Mat 3 => B⁻¹.transpose * Z * B⁻¹) h
    have he : B⁻¹.transpose * B.transpose = 1 := by rw [← transpose_mul,B.mul_nonsing_inv hu,transpose_one]
    simp only [gram,mul_neg,neg_mul,mul_assoc,B.mul_nonsing_inv hu,mul_one] at h'
    rw [← mul_assoc B⁻¹.transpose B.transpose,he,one_mul] at h'
    simpa only [transpose_mul,mul_assoc] using h'
  rw [generator,transpose_smul,Matrix.smul_mul,Matrix.mul_smul,hd,smul_neg]

theorem generator_coord (hB : B.det ≠ 0) (t : ℝ) (u : Vec 3) (i : Fin 3) :
    component B i ((generator a B t).mulVec u) =
      ((t : ℂ) * Complex.I * (2 * (a i : ℂ))) * component B i u := by
  rw [generator,smul_mulVec,map_smul,smul_eq_mul]
  change _ * B⁻¹.mulVec ((grade 0 a B).mulVec u) i = _ * B⁻¹.mulVec u i
  rw [grade,mulVec_mulVec,← mul_assoc,← mul_assoc,B.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hB),
    one_mul,← mulVec_mulVec,mulVec_diagonal]
  push_cast
  ring

private theorem cayley_coord {X : Mat 3} (hn : (1-X).det ≠ 0)
    {p : Vec 3 →L[ℂ] ℂ} {c : ℂ} (hd : 1-c ≠ 0)
    (he : ∀ u, p (X.mulVec u) = c * p u) (u : Vec 3) :
    p ((cayley X).mulVec u) = ((1+c)/(1-c)) * p u := by
  have hm : (1-X) * cayley X = 1+X := by
    rw [cayley,← mul_assoc,show (1-X)*(1+X) = (1+X)*(1-X) by noncomm_ring,mul_assoc,
      mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hn),mul_one]
  have h := congrArg (fun T : Mat 3 => p (T.mulVec u)) hm
  dsimp only at h
  rw [←mulVec_mulVec,sub_mulVec,one_mulVec,map_sub,he,add_mulVec,one_mulVec,map_add,he] at h
  rw [div_mul_eq_mul_div,eq_div_iff hd]
  linear_combination h

def speed (t : ℝ) : ℂ := (t:ℂ) * Complex.I * 2
def phase (t : ℝ) : ℂ := (1 + speed t) / (1 - speed t)

theorem cayley_powers (J : Indices a) (hB : B.det ≠ 0) {t : ℝ} (hn : (1-generator a B t).det ≠ 0)
    (hd : 1 - speed t ≠ 0) (n : ℕ) (u : Vec 3) :
    let R := cayley (generator a B t)
    component B J.i ((R ^ n).mulVec u) = phase t ^ n * component B J.i u ∧
      component B J.j ((R ^ n).mulVec u) = component B J.j u := by
  let R := cayley (generator a B t)
  have hi (u : Vec 3) : component B J.i (R.mulVec u) = phase t * component B J.i u := by
    apply cayley_coord hn hd
    intro v
    simp only [generator_coord hB,J.hi,speed,Int.cast_one,mul_one]
  have hj (u : Vec 3) : component B J.j (R.mulVec u) = component B J.j u := by
    have hh := cayley_coord hn (p:=component B J.j) (c:=0) (by simp)
      (fun v => by simp [generator_coord hB,J.hj]) u
    simpa [R] using hh
  change component B J.i ((R ^ n).mulVec u) = _ ∧ component B J.j ((R ^ n).mulVec u) = _
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',pow_succ',←mulVec_mulVec,hi,hj,ih.1,ih.2,mul_assoc]; exact ⟨rfl,rfl⟩

end Rotation

end
end ZilberPink.Fuchsian.SpinSquare
