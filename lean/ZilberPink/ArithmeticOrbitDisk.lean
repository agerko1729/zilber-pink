import ZilberPink.ArithmeticOrbitChart
import ZilberPink.CurveParameter

/-!
# An analytic scalar on coefficient conjugates fills a disk up to countably many values
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open Metric Module
namespace LowerDimension
variable {k n d : ℕ} {A : Set (Vec k)} {U : Set (Vec n)} {F : Vec n → Vec k}

variable {p : Vec n} (C : Specialization.Chart p k)

theorem orbit_on_line (v : Vec k) :
    ∃ N ∈ 𝓝 (0 : ℂ), {z ∈ N | ¬ ∃ σ : ArithmeticAut, σ ∘ p = C.g (z • v)}.Countable := by
  let g := fun t : Vec 1 => t 0 • v
  have he : g 0 = 0 := zero_smul _ _
  have hg : AnalyticAt ℂ g 0 := (analyticAt_pi_iff.mp (show AnalyticAt ℂ id (0 : Vec 1) from analyticAt_id) (0 : Fin 1)).smul analyticAt_const
  have ht := (C.analytic.comp_of_eq hg he).eventually_analyticAt
  have hh : ∀ᶠ t in 𝓝 0, Specialization.Specializes p (C.g (g t)) :=
    (he ▸ hg.continuousAt.tendsto).eventually C.lands
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (ht.and hh)
  have hd := small_off_orbit_of_map (f₀:=C.g ∘ g) (by rw [Function.comp_apply,he,C.center])
    isOpen_ball (isConnected_ball hr).isPreconnected (mem_ball_self hr)
    (fun _ hz => (h hz).1) (fun _ hz => (h hz).2)
  let f := fun z : ℂ => fun _ : Fin 1 => z
  have hf : Continuous f := continuous_pi fun _ => continuous_id
  refine ⟨f ⁻¹' ball 0 r,hf.continuousAt (ball_mem_nhds 0 hr),?_⟩
  exact (hd.countable le_rfl).preimage (show Injective f from fun _ _ hz => congrFun hz 0)

/-- The tuple of coefficients need not be algebraically independent.
An analytic scalar either stays fixed or takes all but countably many
values in a neighborhood of its central value on the arithmetic orbit. -/
theorem orbit_fills_disk {f : Vec k → ℂ} {K : Set ℂ} (hf : AnalyticAt ℂ f 0)
    (h : ∀ᶠ t in 𝓝 0, (∃ σ : ArithmeticAut, σ ∘ p = C.g t) → f t ∈ K) :
    (∀ᶠ t in 𝓝 0, f t = f 0) ∨ ∃ U ∈ 𝓝 (f 0), (U \ K).Countable := by
  by_cases hh : ∃ U ∈ 𝓝 (f 0), (U \ K).Countable
  · exact .inr hh
  left
  obtain ⟨r,hr,ht⟩ := Metric.mem_nhds_iff.mp hf.eventually_analyticAt
  filter_upwards [ball_mem_nhds _ hr] with v hv
  let g := fun z : ℂ => f (z • v)
  have he : g 0 = f 0 := by simp only [g,zero_smul]
  have ha : AnalyticOnNhd ℂ g (closedBall 0 1) := by
    intro z hz
    have h₁ : ‖z‖ ≤ 1 := by simpa using hz
    have h₂ : z • v ∈ ball 0 r := by
      simp only [mem_ball,dist_zero_right,norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg v) h₁).trans_lt (by simpa using hv)
    exact (ht h₂).comp_of_eq (analyticAt_id.smul analyticAt_const) rfl
  rcases (ha 0 (by simp)).eventually_constant_or_nhds_le_map_nhds with hl | hl
  · have h₁ : g 1 = g 0 := ha.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_closedBall 0 1).isPreconnected (by simp) hl (by simp)
    simpa only [g,one_smul,zero_smul] using h₁
  obtain ⟨N,hN,hd⟩ := orbit_on_line C v
  have hv : Tendsto (fun z : ℂ => z • v) (𝓝 0) (𝓝 0) := by
    simpa only [zero_smul] using (show Continuous (fun z : ℂ => z • v) by fun_prop).tendsto 0
  let W := {z ∈ N | (∃ σ : ArithmeticAut, σ ∘ p = C.g (z • v)) → g z ∈ K}
  have hW : W ∈ 𝓝 0 := inter_mem hN (hv.eventually h)
  have hU : g '' W ∈ 𝓝 (f 0) := by rw [← he];exact hl (Filter.image_mem_map hW)
  exfalso
  apply hh
  refine ⟨_,hU,(hd.image g).mono ?_⟩
  rintro _ ⟨⟨t,⟨ht,hu⟩,rfl⟩,hn⟩
  exact ⟨t,⟨ht,fun hs => hn (hu hs)⟩,rfl⟩

end LowerDimension
end
end ZilberPink.Coordinates
