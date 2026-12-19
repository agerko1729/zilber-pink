import ZilberPink.DirichletDistanceContact

/-!
# Regular boundaries and transverse directions
-/

namespace ZilberPink.Energy.Dirichlet

open Filter Set TraceDistance
open scoped Topology
noncomputable section

def RegularBoundary (S : Set ℂ) : Prop :=
  ∀ z ∈ frontier S, ∃ f : ℂ → ℝ, ContDiffAt ℝ 2 f z ∧ f z = 0 ∧ fderiv ℝ f z ≠ 0 ∧
    ∀ᶠ y in 𝓝 z, (y ∈ S ↔ 0 ≤ f y)

namespace RegularBoundary

variable {S : Set ℂ}

theorem image (h : RegularBoundary S) (e : ℂ ≃ₜ ℂ) (hd : Differentiable ℝ (e : ℂ → ℂ))
    (hi : ContDiff ℝ 2 (e.symm : ℂ → ℂ)) : RegularBoundary (e '' S) := by
  intro y hy
  rw [← e.image_frontier] at hy
  obtain ⟨z,hz,rfl⟩ := hy
  obtain ⟨f,hf,he,hl,hu⟩ := h z hz
  have ht : ContDiffAt ℝ 2 (f ∘ e.symm) (e z) :=
    ((e.symm_apply_apply z).symm ▸ hf).comp _ hi.contDiffAt
  refine ⟨f ∘ e.symm,ht,by simp [he],?_,?_⟩
  · intro hh
    apply hl
    have heq : (f ∘ e.symm) ∘ e = f := funext fun x => congrArg f (e.symm_apply_apply x)
    rw [← heq,fderiv_comp z (ht.differentiableAt (by norm_num)) (hd z),hh,ContinuousLinearMap.zero_comp]
  have ht' : Tendsto e.symm (𝓝 (e z)) (𝓝 z) := by simpa using e.symm.continuous.tendsto (e z)
  filter_upwards [ht'.eventually hu] with y hy
  exact ⟨fun ⟨x,hx,he'⟩ => hy.mp (by rwa [← he',e.symm_apply_apply]),
    fun hh => ⟨_,hy.mpr hh,e.apply_symm_apply y⟩⟩

theorem dense (h : RegularBoundary S) {z : ℂ} (hz : z ∈ frontier S) : Dense {v | approaches S z v} := by
  obtain ⟨f,hf,he,hl,hu⟩ := h z hz
  let A := fderiv ℝ f z
  have ht (v : ℂ) (hv : A v ≠ 0) : approaches S z v := by
    by_contra ha
    let L (t : ℝ) := z + t • v
    have hL : HasDerivAt L v 0 := by
      simpa only [one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add z
    have h₀ : L 0 = z := by simp [L]
    have h₁ : Tendsto L (𝓝 0) (𝓝 z) := h₀ ▸ hL.continuousAt.tendsto
    have hmax : IsLocalMax (f ∘ L) 0 := by
      filter_upwards [not_frequently.mp ha,h₁.eventually hu] with t hh htz
      by_cases ht : t = 0
      · subst t; rfl
      change f (L t) ≤ f (L 0)
      rw [h₀,he]
      exact le_of_lt (lt_of_not_ge fun h => hh ⟨ht,htz.mpr h⟩)
    have hd : DifferentiableAt ℝ f (L 0) := h₀.symm ▸ hf.differentiableAt (by norm_num)
    have he' := hmax.hasDerivAt_eq_zero (hd.hasFDerivAt.comp_hasDerivAt 0 hL)
    rw [h₀] at he'
    exact hv he'
  intro v
  by_contra hv
  have ha : A =ᶠ[𝓝 v] fun _ => 0 := by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hv] with w hw
    by_contra hh
    exact hw (subset_closure (ht w hh))
  exact hl (A.hasFDerivAt.fderiv.symm.trans (ha.fderiv_eq.trans (fderiv_const_apply _)))

end RegularBoundary
end
end ZilberPink.Energy.Dirichlet
