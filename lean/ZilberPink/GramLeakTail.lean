import ZilberPink.GramLeakSpectrum
import ZilberPink.GramLeakShift

namespace ZilberPink.GramLeak

open Set Function Filter
open scoped Topology
noncomputable section

open Matrix Unitary
open scoped ComplexOrder
variable {I : Type} [Fintype I] [DecidableEq I]

/-- The excess of the positive singular logarithms above b. -/
def excess (T : Matrix I I ℂ) (b : ℝ) :=
  ∑ i, max 0 (Real.log (max 1 (square T i)) / 2 - b)

def moment (T : Matrix I I ℂ) := ∑ i, (Real.log (max 1 (square T i)) / 2)^2

theorem excess_nonneg (T : Matrix I I ℂ) (b : ℝ) : 0 ≤ excess T b :=
  Finset.sum_nonneg fun _ _ => le_max_left ..

theorem excess_le_moment (T : Matrix I I ℂ) (b : ℝ) : (4*b)*excess T b ≤ moment T := by
  rw [excess,moment,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  let a := Real.log (max 1 (square T i)) / 2
  change (4*b)*max 0 (a-b) ≤ a^2
  rcases le_total 0 (a-b) with h | h
  · rw [max_eq_right h];nlinarith only [sq_nonneg (a-2*b)]
  · rw [max_eq_left h,mul_zero];exact sq_nonneg _

theorem mass_scale (T : Matrix I I ℂ) (c : ℝ) :
    mass ((c:ℂ) • T) = ∏ i, (1 + c^2*square T i) := by
  let h := isHermitian_mul_conjTranspose_self T
  have he : ((c:ℂ) • T)*((c:ℂ) • T)ᴴ = (c^2:ℝ) • (T*Tᴴ) := by
    rw [conjTranspose_smul,smul_mul_assoc,mul_smul_comm,smul_smul]
    ext i j
    simp [pow_two,Complex.real_smul]
  unfold mass
  conv_lhs => rw [he,h.spectral_theorem,conjStarAlgAut_apply,← smul_mul_assoc,← mul_smul_comm,
    det_one_add_mul_comm,← mul_assoc,coe_star_mul_self,one_mul,
    ← diagonal_smul,← diagonal_one,diagonal_add,det_diagonal]
  rw [norm_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  change ‖(1:ℂ)+(c^2:ℝ) • (square T i:ℂ)‖ = _
  have hi := square_nonneg T i
  rw [Complex.real_smul,← Complex.ofReal_mul,← Complex.ofReal_one,← Complex.ofReal_add,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]

private theorem scaled_log {a b : ℝ} (ha : 0 ≤ a) :
    Real.log (1+(Real.exp (-b))^2*a) ≤ Real.log 2 + 2*max 0 (Real.log (max 1 a)/2-b) := by
  let u := max 0 (Real.log (max 1 a)/2-b)
  have h1 : 1 ≤ Real.exp (2*u) := Real.one_le_exp_iff.mpr (by unfold u;positivity)
  have h2 : Real.exp (-b)^2*a ≤ Real.exp (2*u) := calc
    _ ≤ Real.exp (-b)^2 * max 1 a := mul_le_mul_of_nonneg_left (le_max_right ..) (sq_nonneg _)
    _ = Real.exp ((-b)+(-b)+Real.log (max 1 a)) := by
      rw [Real.exp_add,Real.exp_add,Real.exp_log (by positivity),pow_two]
    _ ≤ _ := Real.exp_le_exp.mpr (by unfold u;linarith [le_max_right 0 (Real.log (max 1 a)/2-b)])
  change _ ≤ Real.log 2 + 2*u
  rw [← Real.log_exp (2*u),← Real.log_mul (by norm_num) (by positivity)]
  exact Real.log_le_log (by positivity) (by linarith)

theorem attenuated (T : Matrix I I ℂ) (b : ℝ) :
    logVol ((Real.exp (-b):ℂ) • T) ≤ Fintype.card I * Real.log 2 / 2 + excess T b := by
  have he (i : I) : 1 + Real.exp (-b)^2*square T i ≠ 0 := by
    have hi := square_nonneg T i
    positivity
  rw [logVol,mass_scale,Real.log_prod (fun i _ => he i),excess]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => scaled_log (b := b) (square_nonneg T i))
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum] at h
  linarith only [h]

end
end ZilberPink.GramLeak
