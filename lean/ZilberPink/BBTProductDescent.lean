import ZilberPink.ThinRemovable
import ZilberPink.AnalyticCritical
import ZilberPink.ConstantRank

/-!
# Analytic descent through a holomorphic map open at a point

Continuity on a neighborhood suffices for the removable
singularity argument along the critical values.
-/

namespace ZilberPink.Coordinates

open Filter Set Module Function
open scoped Topology

variable {m n : ℕ} {f : Vec m → Vec n} {u : Vec n → ℂ} {x : Vec m}

private theorem analyticAt_of_comp_surj (hf : AnalyticAt ℂ f x) (h : AnalyticAt ℂ (u ∘ f) x)
    (hs : Surjective (fderiv ℂ f x)) : AnalyticAt ℂ u (f x) := by
  have hr : (fderiv ℂ f x).toLinearMap.range = ⊤ := LinearMap.range_eq_top.mpr hs
  have hr' : ∀ᶠ y in 𝓝 x, finrank ℂ (fderiv ℂ f y).toLinearMap.range ≤
      finrank ℂ (fderiv ℂ f x).toLinearMap.range := by
    rw [hr]
    exact Eventually.of_forall fun _ => Submodule.finrank_mono le_top
  obtain ⟨P,g,hg,h₀,_,he⟩ := ConstantRank.exists_slice hf hr'
  have hv : AnalyticAt ℂ ((u ∘ f) ∘ (g ∘ P)) (f x) := h.comp_of_eq (hg.comp (P.analyticAt _)) h₀
  apply hv.congr
  rw [← hf.hasStrictFDerivAt.map_nhds_eq_of_surj hr]
  exact he.mono fun y hy => congrArg u hy.symm

theorem analyticAt_of_comp_open (hf : AnalyticAt ℂ f x) (h : AnalyticAt ℂ (u ∘ f) x)
    (hm : map f (𝓝 x) = 𝓝 (f x)) (hc : ∀ᶠ y in 𝓝 (f x), ContinuousAt u y) :
    AnalyticAt ℂ u (f x) := by
  obtain ⟨U,hU,ho,hx⟩ := mem_nhds_iff.mp (hf.eventually_analyticAt.and h.eventually_analyticAt)
  let T := f '' {y ∈ U | ¬ Surjective (fderiv ℂ f y)}
  have ht : ThinImage T := thinImage_critical_values ho (fun _ hy => (hU hy).1)
  have ha : ∀ᶠ y in 𝓝 (f x), y ∉ T → AnalyticAt ℂ u y := by
    rw [← hm,eventually_map]
    filter_upwards [ho.mem_nhds hx] with y hy hn
    exact analyticAt_of_comp_surj (hU hy).1 (hU hy).2 (Classical.byContradiction fun h' => hn ⟨y,⟨hy,h'⟩,rfl⟩)
  have hb := hc.self_of_nhds.norm.eventually_lt continuousAt_const (lt_add_one ‖u (f x)‖)
  obtain ⟨v,hv,he⟩ := ht.removable ha (hb.mono fun _ hy _ => hy.le)
  exact hv.congr ((he.and hc).mono fun _ hy => hy.1 hy.2)

end ZilberPink.Coordinates
