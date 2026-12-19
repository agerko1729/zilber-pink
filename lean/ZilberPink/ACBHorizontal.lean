import ZilberPink.ACBDisk
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# Extending transversality to the puncture

The off-horizontal entries of the logarithmic
derivative of an adapted holomorphic frame vanish
on the punctured neighborhood, hence at its center.
-/

namespace ZilberPink.Coordinates.PuncturedLine

open Matrix Filter Set
open scoped Topology Matrix.Norms.Elementwise

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {H F : ℂ → Mat r}

theorem HorizontalDisk.horizontal_extension (h : HorizontalDisk w a Q H) (ha : AnalyticAt ℂ F 0)
    (hf : ∀ᶠ z in 𝓝 0, (F z).det ≠ 0 ∧ ∀ p, step a (F z) p = step a (H z) p) :
    HorizontalFrame a (H ∘ center 0) (F ∘ center 0) := by
  let G := F ∘ center 0
  have hg : AnalyticAt ℂ G 0 := ha.comp_of_eq (analytic_center 0) (center_zero 0)
  have hg' (i j) : AnalyticAt ℂ (fun t => G t i j) 0 := analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hg i) j
  have hn : (G 0).det ≠ 0 := by simpa [G] using hf.self_of_nhds.1
  have hs : ∀ᶠ z in 𝓝[≠] (0 : ℂ), HorizontalFrame a (H ∘ center z) (fun t => G (offset 0 z + t)) := by
    filter_upwards [h,ha.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
      hf.eventually_nhds.filter_mono nhdsWithin_le_nhds] with z hz ha hf
    have he : (fun t => G (offset 0 z + t)) = F ∘ center z := by
      funext t
      simp [G,center,offset]
    rw [he]
    obtain ⟨B,hB⟩ := hz.2
    have hF := ha.comp_of_eq (analytic_center z) (center_zero z)
    exact hB.change_frame (fun i j => analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hF i) j)
      ((tendsto_center z).eventually hf)
  refine ⟨hg',(tendsto_center 0).eventually hf,fun v j => ?_⟩
  apply (mem_step_iff a (G 0) (isUnit_iff_ne_zero.mpr hn) _ _).mpr
  intro i hi
  let u := fun t => ∑ k, (G t)⁻¹ i k * fderiv ℂ (fun s => G s k j) t v
  have hc : ContinuousAt u 0 := tendsto_finsetSum _ fun k _ =>
    (analytic_inverse_frame hg' hn i k).continuousAt.mul ((hg' k j).fderiv.continuousAt.clm_apply continuousAt_const)
  have he : ∀ᶠ z in 𝓝[≠] (0 : ℂ), u (offset 0 z) = 0 := by
    filter_upwards [hs] with z hz
    have hh := (mem_step_iff a _ (isUnit_iff_ne_zero.mpr hz.flags.self_of_nhds.1) _ _).mp (hz.horizontal v j) i hi
    change ∑ k, (G (offset 0 z + 0))⁻¹ i k * fderiv ℂ (fun s => G (offset 0 z + s) k j) 0 v = 0 at hh
    have hs (k : Fin r) : fderiv ℂ (fun s => G (offset 0 z + s) k j) 0 =
        fderiv ℂ (fun s => G s k j) (offset 0 z) := by
      rw [fderiv_comp_add_left (f := fun s => G s k j),add_zero]
    simpa only [add_zero,hs] using hh
  change u 0 = 0
  exact isClosed_singleton.mem_of_tendsto ((hc.tendsto.comp (tendsto_offset 0)).mono_left nhdsWithin_le_nhds) he

end ZilberPink.Coordinates.PuncturedLine
