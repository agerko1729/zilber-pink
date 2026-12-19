import ZilberPink.MarkingHomotopyLift
import ZilberPink.MarkingHomotopyPlane
import ZilberPink.ZVMotion

/-!
# Changing a smooth motion without changing the marking

Two small perturbations of the identity agreeing off
the domain induce the same marking. The inverse homotopy
uses the two given inverse homeomorphisms at the endpoints.
-/

namespace ZilberPink.Energy.Cut

open Set unitInterval Hermitian Function

variable {F Ω Θ : Type*} [TopologicalSpace Ω] [TopologicalSpace Θ]
  {X : FlatCover F Ω} {Y : FlatCover F Θ} {f g : ℂ ≃ₜ ℂ}

theorem MarkedMotion.marked_base (φ : MarkedMotion X Y)
    (hφ : EqOn φ.forward.base g X.base)
    (hg : Differentiable ℝ (g : ℂ → ℂ)) (hf : ContDiff ℝ 1 (f : ℂ → ℂ))
    (hi : ContDiff ℝ 1 (f.symm : ℂ → ℂ))
    (hgd : ∀ z, ‖fderiv ℝ g z - ContinuousLinearMap.id ℝ ℂ‖ ≤ 1/16)
    (hfd : ∀ z, ‖fderiv ℝ f z - ContinuousLinearMap.id ℝ ℂ‖ ≤ 1/16)
    (he : EqOn g f X.baseᶜ) :
    ∃ ψ : MarkedMotion X Y, ψ.forward.base = f ∧ ψ.backward.base = f.symm := by
  have hG : g '' X.base = Y.base := (image_congr hφ).symm.trans φ.forward.bij.image_eq
  have hF : f '' X.base = Y.base := (plane_image_eq he).symm.trans hG
  have hg' : MapsTo g.symm Y.base X.base := by
    rw [← hG]
    rintro _ ⟨z,hz,rfl⟩
    rwa [g.symm_apply_apply]
  have hbij : BijOn f X.base Y.base := hF ▸ f.injective.injOn.bijOn_image
  have hbij' : BijOn f.symm Y.base X.base := by
    refine ⟨?_,f.symm.injective.injOn,fun z hz => ⟨f z,hbij.mapsTo hz,f.symm_apply_apply z⟩⟩
    rw [← hF]
    rintro _ ⟨z,hz,rfl⟩
    rwa [f.symm_apply_apply]
  obtain ⟨H,hc,h₀,h₁,hm⟩ := exists_plane_homotopy hg (hf.differentiable one_ne_zero) hgd hfd he
  rw [hG] at hm
  have hinit (p) : H (0,X.z p) = Y.z (φ.forward.lift p) := by
    rw [h₀,φ.forward.proj,hφ (X.proj p).property]
  obtain ⟨u,hu⟩ := markedMap_of_homotopy hc hm φ.forward.continuous φ.forward.equivariant hinit
    (fun z _ => h₁ z) hbij (fun _ _ => hf.contDiffAt)
  obtain ⟨K,hk,hk₀,hk₁,hkm⟩ := exists_plane_homotopy (hf.differentiable one_ne_zero) hg hfd hgd he.symm
  rw [hF] at hkm
  let L : I × ℂ → ℂ := fun w => g.symm (K (w.1,f.symm w.2))
  have hl : Continuous L := g.symm.continuous.comp (hk.comp (continuous_fst.prodMk (f.symm.continuous.comp continuous_snd)))
  have hlm (t : I) : MapsTo (fun z => L (t,z)) Y.base X.base :=
    fun _ hz => hg' (hkm t (hbij'.mapsTo hz))
  have hl₀ (p) : L (0,Y.z p) = X.z (φ.backward.lift p) := by
    change g.symm (K (0,f.symm (Y.z p))) = _
    rw [hk₀,f.apply_symm_apply,φ.backward.proj]
    apply g.injective
    rw [g.apply_symm_apply,← hφ (φ.backward.bij.mapsTo (Y.proj p).property),φ.right_inv _ (Y.proj p).property]
  have hl₁ (z) : L (1,z) = f.symm z := by simp [L,hk₁]
  obtain ⟨v,hv⟩ := markedMap_of_homotopy hl hlm φ.backward.continuous φ.backward.equivariant hl₀
    (fun z _ => hl₁ z) hbij' (fun _ _ => hi.contDiffAt)
  exact ⟨⟨u,v,fun z _ => by rw [hu,hv,f.symm_apply_apply],fun z _ => by rw [hu,hv,f.apply_symm_apply]⟩,hu,hv⟩

end ZilberPink.Energy.Cut
