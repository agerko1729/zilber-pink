import ZilberPink.AlgebraicLocalAffine

/-!
# Local generators give analytic coordinates at a smooth point
-/

namespace ZilberPink.PrimeChart

open Coordinates ComplexGerms Filter Set
open scoped Topology
noncomputable section

variable {n d : ℕ} {P : Spec n} {x : Vec n} {hx : x ∈ locus P} {g : Fin d → Coord P}

theorem LocalGenerators.analytic_parameter (h : LocalGenerators P hx g) (hr : RegularAt (locus P) x d) :
    ∃ s : Vec d → Vec n, AnalyticAt ℂ s 0 ∧ s 0 = x ∧
      ∀ᶠ t in 𝓝 0, s t ∈ locus P ∧ readTuple P g (s t) = t := by
  obtain ⟨ψ,q,hψ,hq,hψ₀,hl,hr⟩ := hr
  let F := readTuple P g ∘ ψ
  have ha : AnalyticAt ℂ F 0 := (analytic_readTuple P g _).comp hψ
  have hz : F 0 = 0 := by
    funext i
    simp only [F,Function.comp_apply,hψ₀,readTuple,readCoord_eq P hx,Pi.zero_apply]
    exact h.1 i
  have hψt : Tendsto ψ (𝓝 0) (𝓝 x) := hψ₀ ▸ hψ.continuousAt.tendsto
  have hi : Function.Injective (fderiv ℂ F 0) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    apply (RegularAt.tangent_of_parametrization hψ hq hψ₀ (hl.mono fun _ h => h.2) hr).1
    rw [map_zero]
    funext i
    obtain ⟨A,hA,he⟩ := h.local_expression i
    have hh : (fun t => ψ t i) =ᶠ[𝓝 0] fun t => x i + ∑ j, A j (ψ t) * F t j := by
      filter_upwards [hψt.eventually he,hl] with t he ht
      exact sub_eq_iff_eq_add'.mp (he ht.1)
    have hu j : DifferentiableAt ℂ (fun t => A j (ψ t)) 0 := ((hA j).comp_of_eq hψ hψ₀).differentiableAt
    have hf j := (analyticAt_pi_iff.mp ha j).differentiableAt
    rw [← show fderiv ℂ (fun t => ψ t i) 0 v = fderiv ℂ ψ 0 v i from
      DFunLike.congr_fun (fderiv_apply hψ.differentiableAt i) v,hh.fderiv_eq,
      fderiv_const_add,fderiv_fun_sum (fun j _ => (hu j).fun_mul (hf j)),ContinuousLinearMap.sum_apply]
    apply Finset.sum_eq_zero
    intro j _
    rw [fderiv_fun_mul (hu j) (hf j),fderiv_apply ha.differentiableAt j]
    simp [hv,show readTuple P g (ψ 0) = 0 from hz]
  let E := (LinearEquiv.ofBijective (fderiv ℂ F 0).toLinearMap
    ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩).toContinuousLinearEquiv
  have hd : HasStrictFDerivAt F E.toContinuousLinearMap 0 := ha.hasStrictFDerivAt
  let L := hd.localInverse F E 0
  have hL : AnalyticAt ℂ L 0 := hz ▸
    (hd.toOpenPartialHomeomorph F).analyticAt_symm' hd.mem_toOpenPartialHomeomorph_source
      ha hd.hasFDerivAt.fderiv
  have h₀ : L 0 = 0 := by simpa only [hz] using hd.localInverse_apply_image
  have ht : Tendsto L (𝓝 0) (𝓝 0) := by simpa only [h₀] using hL.continuousAt.tendsto
  refine ⟨ψ ∘ L,hψ.comp_of_eq hL h₀,(congrArg ψ h₀).trans hψ₀,?_⟩
  have he : ∀ᶠ t in 𝓝 0, F (L t) = t := hz ▸ hd.eventually_right_inverse
  exact ((ht.eventually hl).and he).mono fun _ h => ⟨h.1.1,h.2⟩

end
end ZilberPink.PrimeChart
