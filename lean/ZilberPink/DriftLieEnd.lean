import ZilberPink.SpinDriftStep
import ZilberPink.EADerivative

/-! Arithmetic jets on the induced endomorphism frame have discrepancy given by the commutator. -/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Coordinates Filter Set Function Infinitesimal
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r n : ℕ} {δ : ArithmeticDerivation} {F : ℂ → Mat r} {x : ℂ}

open EndHodge

private theorem Motion.initial_velocity {G : ℂ → Mat r} (h : Motion δ 1 x F G) : arithVel δ F x = G x := by
  ext i j
  change δ (F x i j) - δ x * deriv F x i j = G x i j
  rw [(h i j).value,deriv_matrix_entry h.left.differentiableAt,add_sub_cancel_right]

private theorem Motion.end_action {T : Mat r} (h : Motion δ n x F (fun t => F t * T)) (hd : (F x).det ≠ 0) :
    Motion δ n x (EndHodge.action ∘ F) (fun t => EndHodge.action (F t) * ad T) := by
  have he : Motion δ n x (fun t => (F t)⁻¹) (fun t => -(T * (F t)⁻¹)) := by
    apply (h.inv hd).congr .rfl
    filter_upwards [(continuous_id.matrix_det.continuousAt.comp h.left.continuousAt).eventually_ne hd] with t ht
    have hu : IsUnit (F t).det := isUnit_iff_ne_zero.mpr ht
    simp only [←mul_assoc,nonsing_inv_mul _ hu,one_mul]
  intro i j
  obtain ⟨u,v,rfl⟩ := exists_index i
  obtain ⟨k,l,rfl⟩ := exists_index j
  simpa only [Function.comp_apply,EndHodge.action,ad,mul_add,EndHodge.pair_mul,mul_one,one_mul,Matrix.add_apply,
    pair_index,Matrix.neg_apply,mul_neg,sub_eq_add_neg] using (h u k).mul (he l v)

private theorem Sample.end_action_jet (h : Sample δ F (fun _ => 0) x) (n : ℕ) :
    Motion δ n x (EndHodge.action ∘ F) (fun t => EndHodge.action (F t) * ad (discrepancy δ F (fun _ => 0) x)) := by
  have hk : Motion δ n x F (fun t => F t * discrepancy δ F (fun _ => 0) x) := by
    apply (h.drift n).congr .rfl
    exact .of_forall fun _ => by simp only [transportJet,zero_mul,zero_add]
  exact hk.end_action h.det

theorem Sample.discrepancy_end (h : Sample δ F (fun _ => 0) x) :
    discrepancy δ (EndHodge.action ∘ F) (fun _ => 0) x = ad (discrepancy δ F (fun _ => 0) x) := by
  rw [discrepancy,(h.end_action_jet 1).initial_velocity,zero_mul,sub_zero,Function.comp_apply,←mul_assoc,
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (action_det_ne h.det)),one_mul]

theorem Sample.endomorphisms (h : Sample δ F (fun _ => 0) x) :
    Sample δ (EndHodge.action ∘ F) (fun _ => 0) x := by
  refine ⟨action_det_ne h.det,fun n => ?_,analyticAt_const⟩
  rw [h.discrepancy_end]
  apply (h.end_action_jet n).congr .rfl
  exact .of_forall fun _ => by simp only [transportJet,zero_mul,zero_add,Function.comp_apply]

end
end ZilberPink.Fuchsian.SpinSquare
