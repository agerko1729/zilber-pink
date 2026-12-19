import ZilberPink.LegendreLine
import ZilberPink.LegendreLocalRank
import ZilberPink.UpperCharts
import ZilberPink.SmoothPeriod

/-!
# A nonconstant integral variation on the twice-punctured affine line
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}

open AffineLine

abbrev Parameter.variation (A : Parameter M) : Variation M 2 := A.charts.variation

theorem shifted_period (F : Finset ℂ) (c : ℂ) (h₀ : c ∈ F) (h₁ : c+1 ∈ F) :
    (shifted F c h₀ h₁).variation.data.p (whole (Space F)) = 1 := by
  let A := shifted F c h₀ h₁
  obtain ⟨u⟩ := (inferInstance : Nonempty (Space F))
  let s : Vec 1 := fun _ => coord u
  have hs : s ∈ AffineLine.domain F := coord_notMem u
  let g := fun t => plot F (s+t)
  have he : g 0 = u := by
    apply coord_injective
    simp only [g,add_zero,coord_plot hs,s]
  let w := A.f u
  let i := A.sheet u
  have hp : 0 < A.variation.data.p (whole (Space F)) := by
    apply A.charts.period_pos (i := u) (f := g) (plot_translate hs) (by rw [he];exact A.charts.covers u)
    intro h
    let t := fun y : ℂ => fun _ : Fin 1 => y - w
    have hd : Continuous t := continuous_pi fun _ => continuous_id.sub continuous_const
    have ht : t w = 0 := funext fun _ => sub_self _
    have hh : Tendsto t (𝓝 w) (𝓝 0) := ht ▸ hd.tendsto w
    have hg : ∀ᶠ y : ℂ in 𝓝 w, s + t y ∈ AffineLine.domain F := by
      apply ((continuous_const.add hd).tendsto w).eventually
      simpa only [Pi.add_apply,ht,add_zero] using (isOpen_domain F).mem_nhds hs
    have hc : i.value =ᶠ[𝓝 w] fun _ => i.value w := by
      filter_upwards [hg,hh.eventually h] with y hy h'
      have hz : A.f (g (t y)) = y := by
        change coord (plot F (s+t y)) - c = y
        rw [coord_plot hy]
        change coord u + (y - (coord u - c)) - c = y
        ring
      change i.value (A.f (g (t y))) = i.value (A.f (g 0)) at h'
      rwa [he,hz] at h'
    exact i.deriv_value_ne (A.charts.covers u) (hc.deriv_eq.trans (deriv_const _ _))
  have hl := A.variation.period_le_sdim (whole (Space F))
  rw [sdim_whole] at hl
  change A.variation.data.p (whole (Space F)) = 1
  omega

theorem usual_period : usual.variation.data.p (whole (Space twice)) = 1 := shifted_period _ _ _ _
end
end ZilberPink.Legendre
