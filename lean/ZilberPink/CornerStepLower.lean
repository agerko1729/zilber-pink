import ZilberPink.CornerStepRescale
import ZilberPink.StepFrameUniform

/-! # Sharp lower estimates for the period denominator on the entire strip -/

namespace ZilberPink.Coordinates.JointCusp

open Matrix Module WeightEstimate NormedSpace StepFrame Tower Filter
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {r k d : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {H F : Vec k × Vec d → Mat r} {N : Fin k → Mat r} {τ : Equiv.Perm (Fin r)}
    {S : FaceSystem N} {T : List (Index k)} {m : Fin r → Index k → ℤ} {b : Basis (Fin r) ℂ (Vec r)}

theorem Pencils.corner_lower (h : Pencils w a Q H (fun i => exp (N i))) (hn : Logs N) (hF : Unwinds a H N F)
    (hτ : ∀ i, a (τ i) = w-a i) (ht : T.Pairwise (· ⊆ ·)) (hb : S.Adapted (T++[Finset.univ]) b m)
    (hr : ∀ i, star (b i) = b i) (R : ℝ) (p : ℤ) :
    ∃ B C : ℝ, 1 < B ∧ 0 < C ∧ ∀ᶠ x in 𝓝 (0 : Vec k × Vec d), ∀ z y, down z = x.1 → admissible y B T → InStrip z y T R →
      Tower.factor y (Corner.degree S w a p (F 0)) T ≤ C * ‖(matrix a τ p (action N z * F x)).det‖^2 := by
  obtain ⟨P,hP⟩ := h.exists_pick hn hF hb p
  obtain ⟨J,hJ⟩ := h.exists_pick hn hF hb (w+1-p)
  obtain ⟨B,C,hB,hC,he⟩ := h.tower_norm hn ht hb hr R
  obtain ⟨L,_,hL⟩ := uniform_transfer hb hP hn ht R
  obtain ⟨M,_,hM⟩ := uniform_transfer hb hJ hn ht R
  let K := StepFrame.constant r C (max L M) * ‖(basisMatrix b).det‖^2
  let f := fun x => ‖(Corner.mixed P J τ (F x)).det‖^2
  have hf : ContinuousAt f 0 :=
    (((Corner.continuous_mixed P J τ).matrix_det.norm.pow 2).continuousAt.comp hF.analytic.continuousAt)
  have hpol := (h.marked ((fun _ => Complex.I),0) ⟨fun _ => by simp,Metric.mem_ball_self zero_lt_one⟩).1
  have hp : 0 < f 0 := pow_pos (norm_pos_iff.mpr (Corner.mixed_ne P J hτ hF.det hpol)) _
  let ε := f 0 / 2
  have hε : 0 < ε := half_pos hp
  have hu : ∀ᶠ x in 𝓝 (0:Vec k × Vec d), ‖x.2‖ ≤ 1/2 :=
    continuousAt_snd.norm.eventually (eventually_le_nhds (by simp))
  refine ⟨B,max (K/ε) 1,hB,by positivity,?_⟩
  filter_upwards [hf.eventually (eventually_ge_nhds (half_lt_self hp)),hu,hF.branches] with x hf hu hF' z y hz hy hs
  have hy' := admissible_mono hy hB.le
  have ht' : wide (-z) y T R := by
    intro i
    have hp := height_ge hy' i
    simp only [Pi.neg_apply,Complex.neg_re,Complex.neg_im,abs_neg,hs.heights,abs_of_pos (zero_lt_one.trans_le hp)]
    exact ⟨hs.width i,le_rfl⟩
  let W := Corner.extract P J τ b (weights m y T) (action N (-z))
  have hw (i j) : ‖W i j‖ ≤ max L M := by
    unfold W Corner.extract
    split
    · exact (hL y hy' _ ht' _ _).trans (le_max_left ..)
    rw [norm_star]
    exact (hM y hy' _ ht' _ _).trans (le_max_right ..)
  have hj := (h.marked _ (hs.inside hy' zero_lt_one hu)).1
  have hg := tower_mixed a τ p _ hτ hj (fun q => (hF' z hz q).symm) hy' b m hC.le (he y hy z hs _ hu) W hw
  have hv : action N (-z) * action N z = 1 := by rw [← action_add hn.commute,neg_add_cancel,action_zero]
  dsimp only at hg
  rw [show (fun i => factor y (m i) T) = weights m y T from rfl] at hg
  unfold W at hg
  rw [Corner.extract_det P J hτ hP hJ hy' hr hv,det_mul,norm_mul,mul_pow,Corner.change_sq hb hy',← mul_assoc] at hg
  have hk := (mul_le_mul_of_nonneg_left hf (factor_pos (Corner.degree S w a p (F 0)) hy' zero_lt_one).le).trans hg
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left (K/ε) 1) (sq_nonneg _))
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ hε).mpr hk

end
end ZilberPink.Coordinates.JointCusp
