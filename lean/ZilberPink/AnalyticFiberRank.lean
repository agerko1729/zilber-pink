import ZilberPink.AnalyticZeroSections

/-!
# A nonmeagre section forces a critical point in the parameter projection
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open Metric Module
namespace LowerDimension
variable {k n d : ℕ} {A : Set (Vec k)} {U : Set (Vec n)} {F : Vec n → Vec k}

variable {G : Vec n → Vec d} {a : Vec k}

theorem critical_of_section (hd : n < k+d) (ho : IsOpen U)
    (hf : AnalyticOnNhd ℂ F U) (hg : AnalyticOnNhd ℂ G U)
    (hn : ¬ IsMeagre (G '' {x ∈ U | F x = a})) :
    a ∈ F '' {x ∈ U | ¬ Surjective (fderiv ℂ F x)} := by
  let H := fun i x => F x i - a i
  have hH (i) : AnalyticOnNhd ℂ (H i) U := fun x hx =>
    (analyticAt_pi_iff.mp (hf x hx) i).sub analyticAt_const
  have hZ : {x ∈ U | ∀ i, H i x = 0} = {x ∈ U | F x = a} := by
    ext z
    simp only [mem_setOf_eq,H,sub_eq_zero,funext_iff]
  have hc := analytic_zero_sectionCover ho hg hH
  rw [hZ] at hc
  obtain ⟨y,b,hb,he⟩ := hc.exists_section_of_nonmeagre hn
  obtain ⟨⟨hU,ha⟩,_⟩ := he.self_of_nhds
  refine ⟨b y,⟨hU,?_⟩,ha⟩
  intro hu
  let f := fderiv ℂ F (b y)
  let g := fderiv ℂ G (b y)
  let t := fderiv ℂ b y
  have hf' : F ∘ b =ᶠ[𝓝 y] (fun _ => a) := he.mono fun _ h => h.1.2
  have hg' : G ∘ b =ᶠ[𝓝 y] id := he.mono fun _ h => h.2
  have h₁ := hf'.fderiv_eq (𝕜 := ℂ)
  have h₂ := hg'.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_const_apply,fderiv_comp _ (hf _ hU).differentiableAt hb.differentiableAt] at h₁
  rw [fderiv_id,fderiv_comp _ (hg _ hU).differentiableAt hb.differentiableAt] at h₂
  have hv (v) : f (t v) = 0 := congrArg (fun T : Vec d →L[ℂ] Vec k => T v) h₁
  have hw (v) : g (t v) = v := congrArg (fun T : Vec d →L[ℂ] Vec d => T v) h₂
  let L := f.toLinearMap.prod g.toLinearMap
  have hL : Surjective L := by
    rintro ⟨p,q⟩
    obtain ⟨x,hx⟩ := hu p
    refine ⟨x+t (q-g x),Prod.ext ?_ ?_⟩
    · change f (x+t (q-g x)) = p
      rw [map_add,hv,add_zero]
      exact hx
    · change g (x+t (q-g x)) = q
      rw [map_add,hw,add_sub_cancel]
  have hle : k+d ≤ n := by simpa [finrank_prod] using LinearMap.finrank_le_finrank_of_surjective hL
  exact hd.not_ge hle

end LowerDimension
end
end ZilberPink.Coordinates
