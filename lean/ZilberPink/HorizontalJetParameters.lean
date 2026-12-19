import ZilberPink.HorizontalJetSlice
import ZilberPink.RestrictedJetKernel

/-!
# Removing independent base directions along the fibers
-/

namespace ZilberPink.Coordinates.Jets

open Filter Module
open scoped Topology
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] {d k : ℕ}
    {f : E → F} {p : E → Vec d}

theorem exists_compressed_parameters (hf : AnalyticAt ℂ f 0)
    (hr : ∀ᶠ y in 𝓝 0, finrank ℂ (fderiv ℂ f y).toLinearMap.range ≤ finrank ℂ (fderiv ℂ f 0).toLinearMap.range)
    (hp : AnalyticAt ℂ p 0) (hp₀ : p 0 = 0)
    (v : Fin k → E) (hv : LinearIndependent ℂ (fun i => fderiv ℂ p 0 (v i)))
    (he : ∀ i, fderiv ℂ f 0 (v i) = 0) :
    ∃ (l : ℕ) (R : E → E) (q : E → Vec l) (A : Vec l → Vec d),
      l + k ≤ d ∧ AnalyticAt ℂ R 0 ∧ R 0 = 0 ∧ AnalyticAt ℂ q 0 ∧ q 0 = 0 ∧
      AnalyticAt ℂ A 0 ∧ A 0 = 0 ∧ ∀ᶠ t in 𝓝 0, f (R t) = f t ∧ p (R t) = A (q t) := by
  let U := (fderiv ℂ f 0).toLinearMap.ker.map (fderiv ℂ p 0).toLinearMap
  let P := LinearMap.toContinuousLinearMap U.subtype.leftInverse
  have hP (u : U) : P u.val = u := LinearMap.leftInverse_apply_of_inj U.ker_subtype u
  have hsur : ∀ w : U, ∃ v, fderiv ℂ f 0 v = 0 ∧ fderiv ℂ (P ∘ p) 0 v = w := by
    intro w
    obtain ⟨t,ht,hpt⟩ := w.property
    refine ⟨t,ht,?_⟩
    rw [fderiv_comp _ P.differentiableAt hp.differentiableAt,P.fderiv,ContinuousLinearMap.comp_apply,
      show fderiv ℂ p 0 t = _ from hpt,hP]
  obtain ⟨R,hR,hR₀,hrec⟩ := exists_transverse_slice hf hr ((P.analyticAt _).comp hp) hsur
  let l := finrank ℂ (fderiv ℂ P 0).toLinearMap.ker
  have hl : l + k ≤ d := by
    let V : Fin k → U := fun i => ⟨fderiv ℂ p 0 (v i),v i,he i,rfl⟩
    have hi : LinearIndependent ℂ V := LinearIndependent.of_comp U.subtype hv
    have hk := hi.fintype_card_le_finrank
    rw [Fintype.card_fin] at hk
    have hd := P.toLinearMap.finrank_range_add_finrank_ker
    have ht : P.toLinearMap.range = ⊤ := LinearMap.range_eq_top.mpr fun w => ⟨w.val,hP w⟩
    rw [ht,finrank_top,show finrank ℂ (Vec d) = d by simp] at hd
    unfold l
    rw [P.fderiv]
    omega
  obtain ⟨K,A,hK,hK₀,hA,hA₀,hf⟩ := exists_kernel_parameters (P.analyticAt 0)
  let q := p ∘ R
  have hq : AnalyticAt ℂ q 0 := hp.comp_of_eq hR hR₀
  have hq₀ : q 0 = 0 := (congrArg p hR₀).trans hp₀
  refine ⟨l,R,K ∘ q,A,hl,hR,hR₀,hK.comp_of_eq hq hq₀,(congrArg K hq₀).trans hK₀,hA,hA₀,?_⟩
  filter_upwards [hrec,(hq₀ ▸ hq.continuousAt.tendsto).eventually hf] with t he hf
  exact ⟨he.1,(hf (he.2.trans (congrArg P hp₀))).symm⟩

end
end ZilberPink.Coordinates.Jets
