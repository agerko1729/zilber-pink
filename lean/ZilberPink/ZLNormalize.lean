import ZilberPink.ZLMax
import ZilberPink.ZLImplicit

/-!
# Jacobian estimates on balls of negligible radius
-/

namespace ZilberPink.Precision.Locus

open Coordinates Separation MvPolynomial Filter Metric
open scoped Topology
noncomputable section

variable {n : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {x y : ℕ → Vec n}

def asOperator : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] (Vec n →L[ℂ] Vec n) where
  toFun A := LinearMap.toContinuousLinearMap A.mulVecLin
  map_add' A B := by
    apply ContinuousLinearMap.ext
    exact Matrix.add_mulVec A B
  map_smul' t A := by
    apply ContinuousLinearMap.ext
    exact Matrix.smul_mulVec t A

def normalized (p : PolyField n) (x : Vec n) : Vec n → Vec n :=
  (asOperator (atPoint p x)⁻¹) ∘ values p

theorem analytic_normalized (p : PolyField n) (x w : Vec n) :
    AnalyticAt ℂ (normalized p x) w :=
  ((asOperator _).analyticAt _).comp (analytic_values _ _)

theorem fderiv_normalized (p : PolyField n) (x w : Vec n) :
    fderiv ℂ (normalized p x) w = asOperator ((atPoint p x)⁻¹ * atPoint p w) := by
  unfold normalized
  rw [fderiv_comp _ (asOperator _).differentiableAt (analytic_values p w).differentiableAt,
    ContinuousLinearMap.fderiv]
  apply ContinuousLinearMap.ext
  intro v
  rw [ContinuousLinearMap.comp_apply,fderiv_values]
  exact Matrix.mulVec_mulVec v (atPoint p x)⁻¹ (atPoint p w)

variable (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop)
include hu

theorem negligible_of_close {w : ℕ → Vec n}
    (hy : ∀ i, Negligible L u g (fun a => x a i - y a i))
    (hw : ∀ᶠ a in (L : Filter ℕ), dist (w a) (x a) ≤ 32 * dist (y a) (x a)) (i : Fin n) :
    Negligible L u g (fun a => x a i - w a i) := by
  have hn := Negligible.sum hu Finset.univ (fun j _ => (hy j).norm)
  apply ((moderate_const hu (32 : ℂ)).mul_negligible hu hn).of_norm_le
  filter_upwards [hw] with a ha
  have hd : ‖x a - y a‖ ≤ ∑ j, ‖x a j - y a j‖ :=
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j =>
      Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
  rw [dist_comm (w a),dist_comm (y a),dist_eq_norm,dist_eq_norm] at ha
  simp only [norm_mul,← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
    (show 0 ≤ ∑ j, ‖x a j - y a j‖ by positivity)]
  rw [show ‖(32 : ℂ)‖ = 32 by norm_num]
  exact (norm_le_pi_norm (x a - w a) i).trans (ha.trans (mul_le_mul_of_nonneg_left hd (by norm_num)))

variable (N : MaximalSystem L u x)
    (hm : ∀ i, Moderate L u g (fun a => x a i)) (hg : Gap L u g x)
include hm hg

theorem MaximalSystem.tendsto_derivative
    (hy : ∀ i, Negligible L u g (fun a => x a i - y a i)) :
    Tendsto (fun a => fderiv ℂ (normalized (N.p a) (x a)) (y a)) L (𝓝 (ContinuousLinearMap.id ℂ (Vec n))) := by
  let A := fun a => atPoint (N.p a) (x a)
  let B := fun a => atPoint (N.p a) (y a)
  have ht (i j) := ((N.low_jac hu.2).entry i j).eval hu hm hy
  have hf : ¬ Negligible L u g (fun a => (A a).det) := by
    apply not_negligible_of_gap (.of_forall N.det)
    have he := hg _ ((N.low_jac hu.2).det hu.2)
    simp only [RingHom.map_det] at he
    exact he
  have hA := moderate_inv hu (A := A) (fun i j => (ht i j).1) (inv_of_not_negligible hf).2
  have hd := negligible_matMul_right hu (A := fun a => (A a)⁻¹) (B := fun a => A a - B a)
    hA (fun i j => (ht i j).2)
  have he (a) : (A a)⁻¹ * (A a - B a) = 1 - (A a)⁻¹ * B a := by
    rw [mul_sub,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (N.det a))]
  have hz : Tendsto (fun a => (A a)⁻¹ * (A a - B a)) (L : Filter ℕ) (𝓝 0) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => (hd i j).tendsto_zero hu
  have hB : Tendsto (fun a => (A a)⁻¹ * B a) (L : Filter ℕ) (𝓝 1) := by
    simpa only [he,sub_sub_cancel,sub_zero] using (tendsto_const_nhds (x := (1 : Matrix (Fin n) (Fin n) ℂ))).sub hz
  have h₁ : asOperator (1 : Matrix (Fin n) (Fin n) ℂ) = ContinuousLinearMap.id ℂ (Vec n) :=
    ContinuousLinearMap.ext Matrix.one_mulVec
  simp only [fderiv_normalized,← h₁]
  exact asOperator.continuous_of_finiteDimensional.continuousAt.tendsto.comp hB

theorem MaximalSystem.derivative_bound
    (hy : ∀ i, Negligible L u g (fun a => x a i - y a i)) :
    ∀ᶠ a in (L : Filter ℕ), ∀ w ∈ ball (x a) (32 * dist (y a) (x a)),
      ‖fderiv ℂ (normalized (N.p a) (x a)) w - ContinuousLinearMap.id ℂ (Vec n)‖ ≤ 1/2 := by
  classical
  let P := fun a w => ‖fderiv ℂ (normalized (N.p a) (x a)) w - ContinuousLinearMap.id ℂ (Vec n)‖ ≤ 1/2
  let D := fun a => ball (x a) (32 * dist (y a) (x a))
  have he (a) : ∃ w, dist w (x a) ≤ 32 * dist (y a) (x a) ∧ (P a w → ∀ v ∈ D a, P a v) := by
    by_cases h : ∀ v ∈ D a, P a v
    · exact ⟨x a,by rw [dist_self]; positivity,fun _ => h⟩
    push Not at h
    obtain ⟨w,hw,h'⟩ := h
    exact ⟨w,(mem_ball.mp hw).le,fun h => (h' h).elim⟩
  choose w hw hP using he
  have ht := N.tendsto_derivative hu hm hg (negligible_of_close hu hy (.of_forall hw))
  filter_upwards [ht.eventually (ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1/2))] with a ha
  apply hP
  rw [dist_eq_norm] at ha
  exact ha.le

end
end ZilberPink.Precision.Locus
