import ZilberPink.ABEJets

/-!
# Order bounds for functions factoring through a constant rank germ

The analytic section gives coordinates in as many variables as
the rank of the map. Pullback along the coordinate map preserves
each lower bound on vanishing order.
-/

namespace ZilberPink.Coordinates.Jets

open Asymptotics Filter Module
open scoped Topology
noncomputable section

variable {d : ℕ} {Q : Type*} [AddCommGroup Q] [Module ℂ Q] [FiniteDimensional ℂ Q]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (F : Q →ₗ[ℂ] (Vec d → ℂ)) {φ : Vec d → E}

private theorem section_coordinates (ha : AnalyticAt ℂ φ 0)
    (hr : ∀ᶠ t in 𝓝 0, finrank ℂ (fderiv ℂ φ t).toLinearMap.range ≤ finrank ℂ (fderiv ℂ φ 0).toLinearMap.range) :
    let r := finrank ℂ (fderiv ℂ φ 0).toLinearMap.range
    ∃ (K : Vec d → Vec r) (C : Vec r → Vec d),
      AnalyticAt ℂ K 0 ∧ K 0 = 0 ∧ AnalyticAt ℂ C 0 ∧ C 0 = 0 ∧ φ =ᶠ[𝓝 0] φ ∘ C ∘ K := by
  let U := (fderiv ℂ φ 0).toLinearMap.range
  let e := (finBasis ℂ U).equivFun.toContinuousLinearEquiv
  obtain ⟨P,g,hg,hg₀,_,he⟩ := ConstantRank.exists_slice ha hr
  let K := fun t => e (P (φ t) - P (φ 0))
  let A := fun y => e.symm y + P (φ 0)
  have hK : AnalyticAt ℂ K 0 := (e.analyticAt _).comp (((P.analyticAt _).comp ha).sub analyticAt_const)
  have hA : AnalyticAt ℂ A 0 := (e.symm.analyticAt _).add analyticAt_const
  have h₀ : A 0 = P (φ 0) := by simp [A]
  refine ⟨K,g ∘ A,hK,by simp [K],hg.comp_of_eq hA h₀,by rw [Function.comp_apply,h₀,hg₀],?_⟩
  exact he.mono fun t ht => by simpa only [Function.comp_apply,A,K,e.symm_apply_apply,sub_add_cancel] using ht

theorem finrank_le_add_rank_box (ha : AnalyticAt ℂ φ 0)
    (hr : ∀ᶠ t in 𝓝 0, finrank ℂ (fderiv ℂ φ t).toLinearMap.range ≤ finrank ℂ (fderiv ℂ φ 0).toLinearMap.range)
    (hf : ∀ v, AnalyticAt ℂ (F v) 0) (he : ∀ v, ∃ h : E → ℂ, F v =ᶠ[𝓝 0] h ∘ φ) (j : ℕ) :
    finrank ℂ Q ≤ finrank ℂ (vanishing F (j+1)) + (j+1)^finrank ℂ (fderiv ℂ φ 0).toLinearMap.range := by
  let r := finrank ℂ (fderiv ℂ φ 0).toLinearMap.range
  obtain ⟨K,C,hK,hK₀,hC,hC₀,hrec⟩ := section_coordinates ha hr
  let L : Q →ₗ[ℂ] (Vec r → ℂ) := LinearMap.pi fun t => (LinearMap.proj (C t)).comp F
  have hL (v) : AnalyticAt ℂ (L v) 0 := (hf v).comp_of_eq hC hC₀
  have ht : Tendsto K (𝓝 0) (𝓝 0) := hK₀ ▸ hK.continuousAt.tendsto
  have hc : Tendsto (C ∘ K) (𝓝 0) (𝓝 0) := (hC₀ ▸ hC.continuousAt.tendsto).comp ht
  have hk : (fun t => ‖K t‖) =O[𝓝 0] fun t => ‖t‖ := by
    simpa only [hK₀,sub_zero] using hK.differentiableAt.isBigO_sub.norm_left.norm_right
  have hl : vanishing L (j+1) ≤ vanishing F (j+1) := by
    intro v hv
    obtain ⟨h,hh⟩ := he v
    have h' : L v ∘ K =ᶠ[𝓝 0] F v := by
      filter_upwards [hh,hc.eventually hh,hrec] with t h₁ h₂ h₃
      exact h₂.trans ((congrArg h h₃.symm).trans h₁.symm)
    exact (((mem_vanishing.mp hv).comp_tendsto ht).trans (hk.pow (j+1))).congr' h' .rfl
  exact (finrank_le_add_box L hL j).trans (Nat.add_le_add_right (Submodule.finrank_mono hl) _)

theorem weight_bound (ha : AnalyticAt ℂ φ 0)
    (hr : ∀ᶠ t in 𝓝 0, finrank ℂ (fderiv ℂ φ t).toLinearMap.range ≤ finrank ℂ (fderiv ℂ φ 0).toLinearMap.range)
    (hf : ∀ v, AnalyticAt ℂ (F v) 0) (he : ∀ v, ∃ h : E → ℂ, F v =ᶠ[𝓝 0] h ∘ φ) (n : ℕ) :
    n * finrank ℂ Q ≤ weight F n + n^(finrank ℂ (fderiv ℂ φ 0).toLinearMap.range+1) := by
  let r := finrank ℂ (fderiv ℂ φ 0).toLinearMap.range
  have h (j : ℕ) (hj : j ∈ Finset.range n) : finrank ℂ Q ≤ finrank ℂ (vanishing F (j+1)) + n^r :=
    (finrank_le_add_rank_box F ha hr hf he j).trans (Nat.add_le_add_left (Nat.pow_le_pow_left (Finset.mem_range.mp hj) r) _)
  simpa only [weight,pow_succ',Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_id]
    using Finset.sum_le_sum h

end
end ZilberPink.Coordinates.Jets
