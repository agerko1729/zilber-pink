import ZilberPink.BBTSquareQuarticInverse
import ZilberPink.BBTSquareQuarticBranches

/-!
# The singular locus of the shifted j-curve
-/

namespace ZilberPink.Legendre.ShiftPlane

open Coordinates Set Filter ComplexGerms
open scoped Topology
noncomputable section

theorem irregular_iff {p : Vec 2} (hp : p ∈ quartic) :
    ¬ RegularAt quartic p 1 ↔ p ∈ nodes := by
  constructor
  · contrapose!
    intro h
    have hn : c p ≠ e p := mt (node_iff hp).mpr h
    have ha : AnalyticAt ℂ inv p := by
      have hi (i : Fin 2) : AnalyticAt ℂ (fun w : Vec 2 => w i) p := analyticAt_pi_iff.mp analyticAt_id i
      have hu : AnalyticAt ℂ u p := ((hi 0).add (hi 1)).div analyticAt_const (by norm_num)
      have hv : AnalyticAt ℂ v p := ((hi 0).sub (hi 1)).div analyticAt_const (by norm_num)
      have hc : AnalyticAt ℂ c p := (analyticAt_const.mul hu).sub analyticAt_const
      have he : AnalyticAt ℂ e p := ((hv.pow 2).sub hu).add analyticAt_const
      exact (hv.mul hc).div (hc.sub he) (sub_ne_zero.mpr hn)
    have hw : ∀ᶠ q in 𝓝 p, c q ≠ e q := by
      have hh : ContinuousAt (fun q => c q - e q) p := by unfold c e u v; fun_prop
      exact (hh.eventually_ne (sub_ne_zero.mpr hn)).mono fun _ h => sub_ne_zero.mp h
    obtain ⟨hs,he⟩ := regular_parameter hp hn
    have hf := analytic_row hs
    have ht : Tendsto row (𝓝 (inv p)) (𝓝 p) := by simpa only [he] using hf.continuousAt.tendsto
    have h₁ : ∀ᶠ s in 𝓝 (inv p), row s ∈ quartic ∧ inv (row s) = s := by
      filter_upwards [near_parameter hs,ht.eventually hw] with s hs hn
      exact ⟨row_mem hs,inv_row hs hn⟩
    have h₂ : ∀ᶠ q in 𝓝 p, q ∈ quartic → row (inv q) = q :=
      hw.mono fun q hn hq => (regular_parameter hq hn).2
    rw [← he] at ha h₂ ⊢
    exact ModularSquare.regular_of_inverse hf ha h₁ h₂
  intro hn
  obtain ⟨s,hs,rfl⟩ := node_parameter hn
  exact not_regular_at_crossing hs

end
end ZilberPink.Legendre.ShiftPlane
