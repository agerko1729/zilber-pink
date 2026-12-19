import ZilberPink.ACBDisk
import ZilberPink.FlagSlice
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Removable singularity in the flag coordinates

Given a polarized limit and a continuous choice of splitting
there, nearby flags have unique lowering coordinates. These
coordinates are holomorphic away from the center and extend
holomorphically to it.
-/

namespace ZilberPink.Coordinates.PuncturedLine

open Matrix Filter Set LowerGauge
open scoped Topology Matrix.Norms.Elementwise

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {H : ℂ → Mat r}

theorem HorizontalDisk.exists_flag_extension (h : HorizontalDisk w a Q H)
    (hc : ContinuousAt H 0) (hd : (H 0).det ≠ 0) :
    ∃ F : ℂ → Mat r, AnalyticAt ℂ F 0 ∧ F 0 = H 0 ∧
      ∀ᶠ z in 𝓝 0, (F z).det ≠ 0 ∧ ∀ p, step a (F z) p = step a (H z) p := by
  let A := sliceCoordinates a (H 0)
  have ha : AnalyticAt ℂ A (H 0) := analytic_sliceCoordinates a hd
  let P := fun T => (A T).det ≠ 0 ∧ (∀ j k, a k ≤ a j → A T j k = (1 : Mat r) j k) ∧
    ∀ p, step a (H 0 * A T) p = step a T p
  have hp : ∀ᶠ T in 𝓝 (H 0), P T := eventually_sliceCoordinates a hd
  have hu := hc.tendsto.eventually hp
  let G := A ∘ H
  have hg : ∀ᶠ z in 𝓝[≠] (0 : ℂ), AnalyticAt ℂ G z := by
    filter_upwards [h,(hc.tendsto.eventually (ha.eventually_analyticAt.and hp.eventually_nhds)).filter_mono
      nhdsWithin_le_nhds,hu.eventually_nhds.filter_mono nhdsWithin_le_nhds] with z hz ht hu
    obtain ⟨hB,F,hF⟩ := hz
    obtain ⟨B,h₀,hB',_⟩ := hF.normalized (by simpa using hB.basis)
    let T := B ∘ offset z
    have he : T z = H z := by simp [T,h₀]
    have hb : AnalyticAt ℂ B 0 := analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr (hB'.analytic i)
    have ht' : AnalyticAt ℂ T z := hb.comp_of_eq (analytic_offset z) (offset_self z)
    have hh : (A ∘ T) =ᶠ[𝓝 z] G := by
      filter_upwards [hu,(tendsto_offset z).eventually hB'.flags,
        ht'.continuousAt.tendsto.eventually (he.symm ▸ ht.2)] with y hy hflags hT
      have hmatch (p) : step a (T y) p = step a (H y) p := by
        simpa only [T,Function.comp_apply,center_offset] using hflags.2 p
      exact eq_of_lower_step_eq hd hT.1 hy.1 hT.2.1 hy.2.1
        (fun p => (hT.2.2 p).trans ((hmatch p).trans (hy.2.2 p).symm))
    exact (ht.1.comp_of_eq ht' he).congr hh
  have hg' : AnalyticAt ℂ G 0 := Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    (hg.mono fun _ hz => hz.differentiableAt) (ha.continuousAt.comp hc)
  let F := fun z => H 0 * G z
  have hf : AnalyticAt ℂ F 0 := by
    refine analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr fun j => ?_
    change AnalyticAt ℂ (fun z => ∑ k, H 0 i k * G z k j) 0
    exact Finset.analyticAt_fun_sum _ fun k _ =>
      analyticAt_const.fun_mul (analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hg' k) j)
  refine ⟨F,hf,by simp [F,G,A,sliceCoordinates_self a hd],?_⟩
  filter_upwards [hu] with z hz
  exact ⟨by rw [show F z = H 0 * A (H z) from rfl,det_mul]; exact mul_ne_zero hd hz.1,hz.2.2⟩

end ZilberPink.Coordinates.PuncturedLine
