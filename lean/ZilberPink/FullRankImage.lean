import ZilberPink.Base
import ZilberPink.ConstantRank

/-!
# Covering a local analytic image by a plot of full rank

Suppose restricting a map to a plot realizes the largest
derivative rank of the ambient map near the center. The
projection onto local coordinates of the image is then a
submersion on the plot.
-/

namespace ZilberPink.ConstantRank

open Coordinates Filter Module Set
open scoped Topology

variable {d k n : ℕ} {F : Vec d → Vec n} {q : Vec k → Vec d}

/-- Every sufficiently nearby image value is realized on the
plot, with parameter satisfying any prescribed germ condition. -/
theorem eventually_image_of_full_rank (hf : AnalyticAt ℂ F 0) (hq : AnalyticAt ℂ q 0)
    (h₀ : q 0 = 0)
    (hr : ∀ᶠ y in 𝓝 0, finrank ℂ (fderiv ℂ F y).toLinearMap.range ≤
      finrank ℂ (fderiv ℂ (F ∘ q) 0).toLinearMap.range)
    {B : Vec k → Prop} (hb : ∀ᶠ t in 𝓝 0, B t) :
    ∀ᶠ y in 𝓝 0, ∃ t, B t ∧ F (q t) = F y := by
  let U := (fderiv ℂ F 0).toLinearMap.range
  have hU : (fderiv ℂ (F ∘ q) 0).toLinearMap.range ≤ U := by
    rw [fderiv_comp 0 (h₀.symm ▸ hf.differentiableAt) hq.differentiableAt, h₀]
    rintro _ ⟨v, rfl⟩
    exact ⟨fderiv ℂ q 0 v, rfl⟩
  obtain ⟨P, g, hg, hg₀, _, he⟩ := exists_slice hf (hr.mono fun _ h => h.trans (Submodule.finrank_mono hU))
  let H := P ∘ F
  let L := H ∘ q
  have hH : AnalyticAt ℂ H 0 := (P.analyticAt _).comp hf
  have hL : AnalyticAt ℂ L 0 := hH.comp_of_eq hq h₀
  have hL₀ : L 0 = H 0 := congrArg H h₀
  have hG : AnalyticAt ℂ (F ∘ g) (L 0) := hL₀.symm ▸ hf.comp_of_eq hg hg₀
  have ht : Tendsto q (𝓝 0) (𝓝 0) := by simpa only [h₀] using hq.continuousAt.tendsto
  have hrec : F ∘ q =ᶠ[𝓝 0] (F ∘ g) ∘ L := ht.eventually he
  have hk : (fderiv ℂ L 0).toLinearMap.ker ≤ (fderiv ℂ (F ∘ q) 0).toLinearMap.ker := by
    rw [hrec.fderiv_eq, fderiv_comp 0 hG.differentiableAt hL.differentiableAt]
    intro v hv
    change fderiv ℂ L 0 v = 0 at hv
    change fderiv ℂ (F ∘ g) (L 0) (fderiv ℂ L 0 v) = 0
    rw [hv, map_zero]
  have hs : (fderiv ℂ L 0).toLinearMap.range = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have h₁ := Submodule.finrank_mono hk
    have h₂ := (fderiv ℂ L 0).toLinearMap.finrank_range_add_finrank_ker
    have h₃ := (fderiv ℂ (F ∘ q) 0).toLinearMap.finrank_range_add_finrank_ker
    have h₄ := hr.self_of_nhds
    have h₅ := (fderiv ℂ L 0).toLinearMap.range.finrank_le
    omega
  have him : L '' {t | B t ∧ F (q t) = F (g (L t))} ∈ 𝓝 (H 0) := by
    rw [← hL₀, ← hL.hasStrictFDerivAt.map_nhds_eq_of_surj hs]
    exact image_mem_map (hb.and hrec)
  filter_upwards [he, hH.continuousAt.eventually him] with y hy hm
  obtain ⟨t, ⟨hbt, ht'⟩, heq⟩ := hm
  exact ⟨t, hbt, ht'.trans ((congrArg (F ∘ g) heq).trans hy.symm)⟩

end ZilberPink.ConstantRank
