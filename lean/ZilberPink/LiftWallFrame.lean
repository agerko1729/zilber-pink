import ZilberPink.ExtensionGeometryMarked
import ZilberPink.WallPlotSource
import ZilberPink.GraphDifferential

/-!
# Horizontal frames under arbitrary holomorphic pullbacks
-/

namespace ZilberPink.Coordinates

open Set Function Filter ComplexGerms WeightEstimate PuncturedLine HorizontalExtension
open scoped Matrix.Norms.Elementwise Topology
noncomputable section

variable {d r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

theorem HorizontalFrame.pull_analytic {H B : Vec d → Mat r} (h : HorizontalFrame a H B)
    {k : ℕ} {g : Vec k → Vec d} (ha : AnalyticAt ℂ g 0) (h₀ : g 0 = 0) :
    HorizontalFrame a (H ∘ g) (B ∘ g) where
  analytic i j := (h.analytic i j).comp_of_eq ha h₀
  flags := (show Tendsto g (𝓝 0) (𝓝 0) by simpa only [h₀] using ha.continuousAt.tendsto).eventually h.flags
  horizontal v j := by
    rw [tangent_comp_analytic h.analytic ha h₀,comp_apply,h₀]
    exact h.horizontal _ _

namespace WeightEstimate

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {H K : E → Mat r} {x : E}

theorem MarkedSource.of_steps (h : MarkedSource w a Q H x) (hp : Polarized w a Q (K x))
    (he : ∀ᶠ t in 𝓝 x, ∀ p, step a (H t) p = step a (K t) p) : MarkedSource w a Q K x := by
  refine ⟨hp,?_⟩
  intro k g hg hg₀
  obtain ⟨F,hF⟩ := h.2 g hg hg₀
  refine ⟨F,hF.analytic,?_,hF.horizontal⟩
  have ht : Tendsto g (𝓝 0) (𝓝 x) := by simpa only [hg₀] using hg.continuousAt.tendsto
  filter_upwards [hF.flags,ht.eventually he] with t h he
  exact ⟨h.1,fun p => (h.2 p).trans (he p)⟩

theorem MarkedSource.of_eventuallyEq (h : MarkedSource w a Q H x) (he : H =ᶠ[𝓝 x] K) :
    MarkedSource w a Q K x := h.of_steps (he.self_of_nhds ▸ h.1) (he.mono fun _ ht p => by rw [ht])

theorem markedAt_iff {H : Vec d → Mat r} {x : Vec d} :
    MarkedAt w a Q H x ↔ MarkedSource w a Q H x := by
  constructor
  · rintro ⟨hp,F,hF⟩
    refine ⟨hp,?_⟩
    intro k q hq hq₀
    let g := fun t => q t-x
    have hg : AnalyticAt ℂ g 0 := hq.fun_sub analyticAt_const
    have h₀ : g 0 = 0 := by simp [g,hq₀]
    exact ⟨F ∘ g,by simpa only [comp_def,g,add_sub_cancel] using hF.pull_analytic hg h₀⟩
  exact fun h => ⟨h.1,h.2 (fun t => x+t) (analyticAt_const.fun_add analyticAt_id) (add_zero _)⟩

end WeightEstimate

end
end ZilberPink.Coordinates
