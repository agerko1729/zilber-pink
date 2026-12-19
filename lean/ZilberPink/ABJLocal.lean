import ZilberPink.ABJSection

/-!
# A local section of the normalized discrepancy

The map to lift is the inverse discrepancy times its
central value. The minus sign in exponential coordinates
implements this orientation of the lift.
-/

namespace ZilberPink.Coordinates.Jets

open Filter Module NormedSpace
open scoped Topology
noncomputable section

open scoped Matrix.Norms.Frobenius

variable {r k : ℕ} {G : Set (Mat r)} {φ : Vec k → Mat r}

theorem section_of_full_rank (hG : RationalGroup G) (hφ : ∀ᶠ w in 𝓝 0, φ w ∈ G)
    (ha : AnalyticAt ℂ φ 0) (hr : finrank ℂ (lieSpace hG) ≤ finrank ℂ (fderiv ℂ φ 0).toLinearMap.range) :
    ∃ F : Mat r → Vec k, AnalyticAt ℂ F 1 ∧ F 1 = 0 ∧
      ∀ᶠ T in 𝓝 1, T ∈ G → (φ (F T))⁻¹ * φ 0 = T := by
  obtain ⟨K,hK,h₀,he⟩ := hG.exists_local_exp
  let V := lieSpace hG
  let T := φ 0
  have hT := hφ.self_of_nhds
  have hD := isUnit_iff_ne_zero.mpr (hG.det_ne hT)
  let A := fun w => T⁻¹ * φ w
  have hA : AnalyticAt ℂ A 0 := analyticAt_const.fun_mul ha
  have hA₀ : A 0 = 1 := T.nonsing_inv_mul hD
  let f := K ∘ A
  have hf : AnalyticAt ℂ f 0 := hK.comp_of_eq hA hA₀
  have hf₀ : f 0 = 0 := (congrArg K hA₀).trans h₀
  let g := fun v : V => T * exp v.val
  have hg : AnalyticAt ℂ g (f 0) := analyticAt_const.fun_mul ((exp_analytic _).comp (V.subtypeL.analyticAt _))
  have heq : φ =ᶠ[𝓝 0] g ∘ f := by
    filter_upwards [hφ,(hA₀ ▸ hA.continuousAt.tendsto).eventually he] with w hw he
    change φ w = T * exp (K (A w)).val
    rw [he (hG.mul_mem _ (hG.inv_mem hT) _ hw)]
    exact (T.mul_nonsing_inv_cancel_left _ hD).symm
  obtain ⟨s,hs,hs₀,hsec⟩ := section_of_factor hf hg heq hr
  rw [hf₀] at hs hs₀ hsec
  let l := fun t => - K t
  have hl : AnalyticAt ℂ l 1 := hK.neg
  have hl₀ : l 1 = 0 := by simp only [l,h₀,neg_zero]
  let F := s ∘ l
  have hF : AnalyticAt ℂ F 1 := hs.comp_of_eq hl hl₀
  have hF₀ : F 1 = 0 := (congrArg s hl₀).trans hs₀
  refine ⟨F,hF,hF₀,?_⟩
  filter_upwards [he,(hl₀ ▸ hl.continuousAt.tendsto).eventually hsec,
    (hF₀ ▸ hF.continuousAt.tendsto).eventually (heq.and hφ)] with t he hs ht hm
  have hp : φ (F t) * t = T := by
    rw [ht.1,Function.comp_apply,show f (F t) = l t from hs]
    change T * exp (-(K t).val) * t = T
    rw [mul_assoc]
    have he' : exp (-(K t).val) * exp (K t).val = 1 := by
      rw [← Matrix.exp_add_of_commute _ _ (Commute.refl (K t).val).neg_left,neg_add_cancel,exp_zero]
    rw [he hm] at he'
    rw [he',mul_one]
  exact (congrArg ((φ (F t))⁻¹ * ·) hp.symm).trans
    (Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr (hG.det_ne ht.2)))

end
end ZilberPink.Coordinates.Jets
