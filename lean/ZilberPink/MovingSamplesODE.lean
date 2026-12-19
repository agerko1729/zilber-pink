import ZilberPink.MovingSamplesWindow

/-!
# Norm estimates for an affine linear comparison system
-/

namespace ZilberPink.Sampling

open Coordinates Filter Set Metric
noncomputable section

variable {n m d : ℕ} {D : Vec d →L[ℂ] Vec m} {J : Vec d →L[ℂ] Vec n}
    {C : Fin m → Fin (m+1) × Fin n → ℂ} {x : Vec m} {B K : ℝ}

theorem affine_derivative_bound (hb : 0 ≤ B) (hk : 0 ≤ K)
    (hc : ∀ i j, ‖C i j‖ ≤ B) (hJ : ‖J‖ ≤ K)
    (h : ∀ v i, D v i = ∑ j, C i j * (Fin.cons 1 x : Vec (m+1)) j.1 * J v j.2) :
    ‖D‖ ≤ ((m:ℝ)+1)*n*K*B*(1+‖x‖) := by
  have he (i : Fin (m+1)) : ‖(Fin.cons 1 x : Vec (m+1)) i‖ ≤ 1+‖x‖ := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    exact (norm_le_pi_norm x j).trans (le_add_of_nonneg_left zero_le_one)
  refine D.opNorm_le_bound (by positivity) fun v => ?_
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [h]
  calc
    _ ≤ ∑ j, ‖C i j * (Fin.cons 1 x : Vec (m+1)) j.1 * J v j.2‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin (m+1) × Fin n, B * (1+‖x‖) * (K*‖v‖) := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul,norm_mul]
      exact mul_le_mul (mul_le_mul (hc _ _) (he _) (norm_nonneg _) hb)
        ((norm_le_pi_norm (J v) j.2).trans ((J.le_opNorm v).trans (mul_le_mul_of_nonneg_right hJ (norm_nonneg _))))
        (norm_nonneg _) (by positivity)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
                            nsmul_eq_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_one]; ring

theorem bound_inner_ball {c : Vec d} {R : ℝ} {f : Vec d → Vec m} (hr : 0 ≤ R)
    (hk : 0 ≤ K) (hsmall : K * R ≤ 1/2)
    (hf : ∀ t ∈ closedBall c R, DifferentiableAt ℂ f t ∧ ‖fderiv ℂ f t‖ ≤ K*(1+‖f t‖)) :
    ∀ t ∈ closedBall c R, ‖f t‖ ≤ 2*(1+‖f c‖) := by
  have hc := mem_closedBall_self (x := c) hr
  have hcont : ContinuousOn (fun t => ‖f t‖) (closedBall c R) :=
    fun t ht => (hf t ht).1.continuousAt.norm.continuousWithinAt
  obtain ⟨z,hz,hm⟩ := (isCompact_closedBall c R).exists_isMaxOn ⟨c,hc⟩ hcont
  have hd : ∀ t ∈ closedBall c R, ‖fderiv ℂ f t‖ ≤ K*(1+‖f z‖) := fun t ht =>
    (hf t ht).2.trans (mul_le_mul_of_nonneg_left (add_le_add_right (hm ht) _) hk)
  have he := (convex_closedBall c R).norm_image_sub_le_of_norm_fderiv_le (fun t ht => (hf t ht).1) hd hc hz
  have hr' : ‖z - c‖ ≤ R := by simpa only [dist_eq_norm] using mem_closedBall.mp hz
  have hs := (mul_le_mul_of_nonneg_left hr' (show 0 ≤ K*(1+‖f z‖) by positivity)).trans
    (show K*(1+‖f z‖)*R ≤ (1+‖f z‖)/2 by
      rw [mul_right_comm]
      linarith only [mul_le_mul_of_nonneg_right hsmall (show 0 ≤ 1+‖f z‖ by positivity)])
  exact fun t ht => (hm ht).trans (by linarith only [he,hs,norm_sub_norm_le (f z) (f c)])

end
end ZilberPink.Sampling
