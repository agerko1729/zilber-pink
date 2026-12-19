import ZilberPink.RegularGerm

/-!
# Smooth parameters and crossing branches on plane curves
-/

namespace ZilberPink.Legendre.ModularSquare

open Coordinates Set Function Filter ComplexGerms
open scoped Topology
noncomputable section

variable {S : Set (Vec 2)} {f : ℂ → Vec 2} {g : Vec 2 → ℂ} {z : ℂ}

theorem regular_of_inverse (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g (f z))
    (h₁ : ∀ᶠ t in 𝓝 z, f t ∈ S ∧ g (f t) = t) (h₂ : ∀ᶠ y in 𝓝 (f z), y ∈ S → f (g y) = y) :
    RegularAt S (f z) 1 := by
  let b : Vec 1 → ℂ := fun t => t 0 + z
  have hb : AnalyticAt ℂ b 0 := (analyticAt_pi_iff.mp analyticAt_id 0).add analyticAt_const
  have he : b 0 = z := zero_add z
  refine ⟨f ∘ b,fun y _ => g y-z,hf.comp_of_eq hb he,AnalyticAt.pi fun _ => hg.sub analyticAt_const,
    congrArg f he,?_,?_⟩
  · have ht : Tendsto b (𝓝 0) (𝓝 z) := he ▸ hb.continuousAt.tendsto
    filter_upwards [ht.eventually h₁] with t ht
    refine ⟨ht.1,funext fun i => ?_⟩
    change g (f (b t)) - z = t i
    rw [ht.2]
    exact (add_sub_cancel_right _ _).trans (congrArg t (Subsingleton.elim 0 i))
  filter_upwards [h₂] with y hy hs
  change f (g y-z+z) = y
  rw [sub_add_cancel,hy hs]

/-- All velocities in a regular plane curve germ lie in a common complex line. -/
theorem collinear {x : Vec 2} (h : RegularAt S x 1) :
    ∃ v : Vec 2, ∀ (F : ℂ → Vec 2) (t : ℂ) (w : Vec 2),
      F t = x → HasDerivAt F w t → (∀ᶠ s in 𝓝 t, F s ∈ S) → ∃ c : ℂ, w = c • v := by
  obtain ⟨ψ,q,hψ,hq,h₀,hl,hr⟩ := h
  have hq₀ : q x = 0 := by rw [← h₀]; exact hl.self_of_nhds.2
  let L := fderiv ℂ ψ 0
  refine ⟨L 1,fun F t w he hd hm => ?_⟩
  have ht : Tendsto F (𝓝 t) (𝓝 x) := he ▸ hd.continuousAt.tendsto
  have hf : ψ ∘ (q ∘ F) =ᶠ[𝓝 t] F := hm.mp (ht.eventually hr)
  let u := fderiv ℂ q x w
  have hq' : HasFDerivAt q (fderiv ℂ q x) (F t) := by rw [he]; exact hq.differentiableAt.hasFDerivAt
  have hψ' : HasFDerivAt ψ L ((q ∘ F) t) := by
    rw [Function.comp_apply,he,hq₀]
    exact hψ.differentiableAt.hasFDerivAt
  have he' : w = L u := hd.unique ((hψ'.comp_hasDerivAt t (hq'.comp_hasDerivAt t hd)).congr_of_eventuallyEq hf.symm)
  have hu : u = u 0 • (1 : Vec 1) := by
    funext i
    exact (congrArg u (Subsingleton.elim i 0)).trans (mul_one _).symm
  exact ⟨_,he'.trans ((congrArg L hu).trans (map_smul ..))⟩

end
end ZilberPink.Legendre.ModularSquare
