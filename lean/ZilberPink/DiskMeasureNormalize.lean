import ZilberPink.DiskMeasureLog
import ZilberPink.DiskMeasureIntegral

/-!
# Heights and integrable logarithms of integral polynomials
-/

namespace ZilberPink.Precision.DiskMoments

open Coordinates DiskObstruction
noncomputable section

namespace MeasureConstruction

variable {n : ℕ} {f g : Vec n → ℝ} {d e : ℝ}

open MeasureTheory Filter
variable {μ : Measure (Vec n)} [IsProbabilityMeasure μ] {M : ℝ}

theorem continuous_fs : Continuous (fs : Vec n → ℝ) := by
  unfold fs
  exact (continuous_const.add (continuous_finsetSum _ fun i _ => (continuous_apply i).norm.pow 2)).log
    (fun z => by change 1 + ∑ i, ‖z i‖^2 ≠ 0; positivity)

def scale (p : ZPoly n) (m : ℕ) (z : Vec n) := ‖MvPolynomial.eval z (cast n p)‖ * Real.exp (-(m*(fs z/2)))

theorem Respects.normalized (h : Respects μ M) {p : ZPoly n} (hp : p ≠ 0) {m : ℕ} (hm : p.totalDegree ≤ m) :
    (∀ᵐ z ∂μ, z ∈ principal p) ∧ Integrable (fun z => Real.log (scale p m z)) μ ∧
      0 ≤ m*M + ∫ z, Real.log (scale p m z) ∂μ := by
  have hc : Continuous (scale p m) :=
    (MvPolynomial.continuous_eval _).norm.mul (continuous_const.mul (continuous_fs.div_const _)).neg.rexp
  let C := (n:ℝ)*(m:ℝ) + height p
  have hC : 0 ≤ C := add_nonneg (by positivity) (height_nonneg hp)
  have hcoeff (e : Fin n →₀ ℕ) : ‖(cast n p).coeff e‖ ≤ Real.exp (height p) :=
    (coeff_le_size _ e).trans ((height_iff hp).mp le_rfl)
  have he (z : Vec n) (A : ℝ) : scale p m z ≤ Real.exp A ↔
      ‖MvPolynomial.eval z (cast n p)‖ ≤ Real.exp (m*(fs z/2)+A) := by
    rw [scale,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),Real.exp_add,mul_comm (Real.exp A)]
  have hb (z : Vec n) : scale p m z ≤ Real.exp C := by
    apply (he z C).mpr
    let B := fs z/2
    have h₀ : 1 ≤ Real.exp B := Real.one_le_exp_iff.mpr (div_nonneg (fs_nonneg z) (by norm_num))
    have hx := fs_bound z
    have hh := (polynomial_eval_bounds (cast n p) (y:=0) (E:=Real.exp B) h₀ (Real.exp_nonneg _)
      (Real.exp_nonneg _) hcoeff hx
      (by simpa using (show ∀ _ : Fin n, 1 ≤ Real.exp B from fun _ => h₀)) (by simpa using hx)).1
    rw [Fintype.card_fin,cast_degree] at hh
    refine hh.trans ?_
    calc
      _ ≤ (Real.exp (m:ℝ))^n * (Real.exp (height p) * (Real.exp B)^m) := by
        gcongr
        exact (add_le_add_left (Nat.cast_le.mpr hm) _).trans (Real.add_one_le_exp _)
      _ = _ := by unfold C B; rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add]; congr 1; ring
  obtain ⟨ha,hi,hv⟩ := log_of_majorants hc hC hb (fun g hg hg' h' => h p hp m hm g hg hg' fun z => (he z _).mp (h' z))
  refine ⟨ha.mono (fun z hz => ?_),hi,hv⟩
  exact norm_pos_iff.mp (pos_of_mul_pos_left hz (Real.exp_nonneg _))

theorem Respects.at_infinity (h : Respects μ M) : Integrable (fun z => fs z/2) μ ∧ (∫ z, fs z/2 ∂μ) ≤ M := by
  obtain ⟨_,hi,hv⟩ := h.normalized (p:=1) one_ne_zero (m:=1) (by simp)
  simp only [scale,map_one,norm_one,one_mul,Nat.cast_one,Real.log_exp,integral_neg] at hi hv
  exact ⟨by simpa using hi.neg,by linarith⟩

def logNorm (p : ZPoly n) (z : Vec n) := Real.log ‖MvPolynomial.eval z (cast n p)‖

theorem Respects.polynomial (h : Respects μ M) {p : ZPoly n} (hp : p ≠ 0) :
    (∀ᵐ z ∂μ, z ∈ principal p) ∧ Integrable (logNorm p) μ ∧
      0 ≤ p.totalDegree*(M - ∫ z, fs z/2 ∂μ) + ∫ z, logNorm p z ∂μ := by
  let m := p.totalDegree
  obtain ⟨ha,hi,hv⟩ := h.normalized hp le_rfl
  have he : (fun z => Real.log (scale p m z) + m*(fs z/2)) =ᵐ[μ] logNorm p := by
    filter_upwards [ha] with z hz
    rw [scale,Real.log_mul (norm_ne_zero_iff.mpr hz) (Real.exp_ne_zero _),Real.log_exp,logNorm]
    ring
  have hj := h.at_infinity.1.const_mul (m:ℝ)
  refine ⟨ha,(hi.add hj).congr he,?_⟩
  have hh := integral_congr_ae he
  rw [integral_add hi hj,integral_const_mul] at hh
  linarith only [hh,hv]

end MeasureConstruction
end
end ZilberPink.Precision.DiskMoments
