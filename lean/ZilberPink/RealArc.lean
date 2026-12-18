import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Module.Connected
import ZilberPink.Period

/-!
# Real-analytic arcs in rational matrix groups

Complexifying the scalar power series of each entry gives a
holomorphic germ with the same derivative. The identity theorem
extends every group equation to a common disk of analyticity of
the entries, even if the family of equations is infinite.
-/

namespace ZilberPink.Coordinates

open Filter Set
open scoped Topology

/-- A complex-valued real-analytic germ at zero extends holomorphically. -/
theorem exists_analytic_extension {f : ℝ → ℂ} (hf : AnalyticAt ℝ f 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ (fun t : ℝ => g t) =ᶠ[𝓝 0] f := by
  obtain ⟨p, R, hp⟩ := hf
  let q := FormalMultilinearSeries.ofScalars ℂ p.coeff
  have hR : p.radius ≤ q.radius := by
    apply FormalMultilinearSeries.radius_le_of_le
    intro n
    simp [q, FormalMultilinearSeries.coeff_ofScalars]
  have hq := q.hasFPowerSeriesOnBall (hp.r_pos.trans_le (hp.r_le.trans hR))
  refine ⟨q.sum, hq.analyticAt, ?_⟩
  filter_upwards [hp.eventually_hasSum] with t ht
  have he (n : ℕ) : q n (fun _ => (t : ℂ)) = p n (fun _ => t) := by
    simp [q, FormalMultilinearSeries.coeff_ofScalars, Complex.real_smul]
  simpa only [FormalMultilinearSeries.sum, he, zero_add] using ht.tsum_eq

private theorem frequently_complex_zero {h : ℂ → ℂ}
    (hh : ∀ᶠ t : ℝ in 𝓝 0, h t = 0) : ∃ᶠ z in 𝓝[≠] (0 : ℂ), h z = 0 := by
  have ht : Tendsto Complex.ofReal (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    exact Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin
      (fun _ hx => by simpa using hx)
  exact ht.frequently (hh.filter_mono nhdsWithin_le_nhds).frequently

variable {r : ℕ} {G : Set (Mat r)}

/-- A holomorphic matrix through the identity that belongs to the group
along the real axis belongs to it on a complex neighborhood. -/
theorem RationalGroup.eventually_mem_of_real (hG : RationalGroup G) {g : ℂ → Mat r}
    (h₀ : g 0 = 1) (hm : ∀ᶠ t : ℝ in 𝓝 0, g t ∈ G)
    (ha : ∀ i j, AnalyticAt ℂ (fun z => g z i j) 0) :
    ∀ᶠ z in 𝓝 (0 : ℂ), g z ∈ G := by
  have ha' : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ i j, AnalyticAt ℂ (fun u => g u i j) z :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => (ha i j).eventually_analyticAt
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp ha'
  have hd : AnalyticAt ℂ (fun z => (g z).det) 0 := by
    simp_rw [Matrix.det_apply']
    apply Finset.analyticAt_fun_sum
    intro σ _
    apply AnalyticAt.mul analyticAt_const
    exact Finset.analyticAt_fun_prod _ fun i _ => ha (σ i) i
  have hd' : ∀ᶠ z in 𝓝 (0 : ℂ), (g z).det ≠ 0 :=
    hd.continuousAt.eventually_ne (by simp [h₀])
  obtain ⟨E, he⟩ := hG.equations
  rw [he] at hm ⊢
  filter_upwards [hd', Metric.ball_mem_nhds 0 hε] with z hz hzb
  refine ⟨hz, fun p hp => ?_⟩
  let entries (u : ℂ) (ij : Fin r × Fin r) := g u ij.1 ij.2
  have hentries (ij : Fin r × Fin r) :
      AnalyticOnNhd ℂ (fun u => entries u ij) (Metric.ball 0 ε) :=
    fun u hu => hball hu ij.1 ij.2
  have han := AnalyticOnNhd.aeval_mvPolynomial (f := entries) hentries p
  simp only [MvPolynomial.aeval_def] at han
  exact han.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (Metric.isConnected_ball hε).isPreconnected (Metric.mem_ball_self hε)
    (frequently_complex_zero (hm.mono fun t ht => ht.2 p hp)) hzb

/-- The derivative of a real-analytic matrix arc through the identity
in a rational group is tangent to a holomorphic arc in the same group. -/
theorem RationalGroup.real_deriv_mem_lie (hG : RationalGroup G) {f : ℝ → Mat r}
    (h₀ : f 0 = 1) (hm : ∀ᶠ t in 𝓝 (0 : ℝ), f t ∈ G)
    (ha : ∀ i j, AnalyticAt ℝ (fun t => f t i j) 0) :
    (fun i j => deriv (fun t => f t i j) 0) ∈ lie G := by
  choose a han he using fun i j => exists_analytic_extension (ha i j)
  let g : ℂ → Mat r := fun z i j => a i j z
  have heq : (fun t : ℝ => g t) =ᶠ[𝓝 0] f := by
    have h : ∀ᶠ t : ℝ in 𝓝 0, ∀ i j, a i j t = f t i j :=
      eventually_all.mpr fun i => eventually_all.mpr fun j => he i j
    exact h.mono fun t ht => Matrix.ext ht
  have hg₀ : g 0 = 1 := by simpa [h₀] using heq.self_of_nhds
  have hgm : ∀ᶠ t : ℝ in 𝓝 0, g t ∈ G := by
    filter_upwards [heq, hm] with t ht ht'
    rw [ht]
    exact ht'
  refine ⟨g, hg₀, hG.eventually_mem_of_real hg₀ hgm han, fun i j => ⟨han i j, ?_⟩⟩
  have hd : HasDerivAt (a i j) (deriv (a i j) 0) ((0 : ℝ) : ℂ) := by
    simpa using (han i j).differentiableAt.hasDerivAt
  exact (hd.comp_ofReal.congr_of_eventuallyEq (he i j).symm).deriv.symm

end ZilberPink.Coordinates
