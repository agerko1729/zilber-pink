import ZilberPink.ComplexTopology
import ZilberPink.ArcParameter
import ZilberPink.PlotEquations

/-!
# Smoothness from a local section of a polynomial coordinate

One original projective coordinate has nonzero derivative along
the section. Its local inverse supplies a standard chart.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set Filter
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n : ℕ} (M : ProjectiveModel X n)

private theorem inverse_component {b : ℂ → Vec n} {z : ℂ} (hb : AnalyticAt ℂ b z)
    {p : MvPolynomial (Fin n) ℂ} (he : ∀ᶠ t in 𝓝 z, MvPolynomial.eval (b t) p = t) :
    ∃ (i : Fin n) (s : ℂ → ℂ), AnalyticAt ℂ s (b z i) ∧ s (b z i) = z ∧
      (∀ᶠ t in 𝓝 z, s (b t i) = t) ∧ ∀ᶠ t in 𝓝 (b z i), b (s t) i = t := by
  let q := fun v : Vec n => MvPolynomial.eval v p
  have hq : AnalyticAt ℂ q (b z) := AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp analyticAt_id) p
  have hh := hq.differentiableAt.hasFDerivAt.comp_hasDerivAt z hb.differentiableAt.hasDerivAt
  have hd : deriv b z ≠ 0 := by
    intro hn
    have hw := hh.unique ((hasDerivAt_id z).congr_of_eventuallyEq he)
    rw [hn,map_zero] at hw
    exact zero_ne_one hw
  obtain ⟨i,hi⟩ : ∃ i, deriv b z i ≠ 0 := by
    by_contra! h
    exact hd (funext h)
  let c := fun t => b t i
  have hc : AnalyticAt ℂ c z := analyticAt_pi_iff.mp hb i
  have hn : deriv c z ≠ 0 := by
    let L : Vec n →L[ℂ] ℂ := ContinuousLinearMap.proj i
    exact (L.hasFDerivAt.comp_hasDerivAt z hb.differentiableAt.hasDerivAt).deriv.symm ▸ hi
  have hl := hc.hasStrictDerivAt.eventually_left_inverse hn
  exact ⟨i,_,hc.analyticAt_localInverse hn,hl.self_of_nhds,hl,hc.hasStrictDerivAt.eventually_right_inverse hn⟩

theorem smooth_curve_of_open_germs {j : Fin n} {T : M.Points → ℂ} (ho : IsOpenMap T)
    (hc : Continuous T) (hj : ∀ x, M.rep x j ≠ 0) (p : MvPolynomial (Fin n) ℂ)
    (hp : ∀ u, MvPolynomial.eval (M.chart j (M.value u)) p = T u)
    (hg : ∀ u, ∃ b : ℂ → Vec n, AnalyticAt ℂ b (T u) ∧
      ∀ᶠ v in 𝓝 u, M.chart j (M.value v) = b (T v)) : M.SmoothOfDim 1 := by
  intro x
  let u := M.point x
  let z := T u
  obtain ⟨b,hb,he⟩ := hg u
  have h₀ : M.chart j x = b z := he.self_of_nhds
  have hn : ∀ᶠ t in 𝓝 z, ∃ v, M.chart j (M.value v) = b t ∧ T v = t := by
    apply ho.nhds_le u
    exact he.mono fun v h => ⟨v,h,rfl⟩
  have hv : ∀ᶠ t in 𝓝 z, MvPolynomial.eval (b t) p = t := by
    filter_upwards [hn] with t ht
    obtain ⟨v,hv,ht⟩ := ht
    rw [← hv,hp,ht]
  obtain ⟨i,s,hs,hs₀,hl,hr⟩ := inverse_component hb hv
  let idx : Fin 1 → Fin n := fun _ => i
  let q := fun t : Vec 1 => s (t 0)
  let a := M.chart j x ∘ idx
  have he₀ : a 0 = b z i := congrFun h₀ i
  have hq₀ : q a = z := (congrArg s he₀).trans hs₀
  have hq : AnalyticAt ℂ q a := hs.comp_of_eq (analyticAt_pi_iff.mp analyticAt_id 0) he₀
  refine ⟨j,hj x,idx,b ∘ q,hb.comp_of_eq hq hq₀,?_,?_⟩
  · have ht : Tendsto q (𝓝 a) (𝓝 z) := hq₀ ▸ hq.continuousAt.tendsto
    have hh : Tendsto (fun t : Vec 1 => t 0) (𝓝 a) (𝓝 (b z i)) := he₀ ▸ (continuous_apply 0).tendsto a
    filter_upwards [hh.eventually hr,ht.eventually hn] with t ht hv
    obtain ⟨v,hv,_⟩ := hv
    exact ⟨funext fun k => ht.trans (congrArg t (Subsingleton.elim _ k)),M.value v,hj _,hv⟩
  apply (M.eventually_point_iff x (fun v => M.rep (M.value v) j ≠ 0 ∧
    b (s (M.chart j (M.value v) i)) = M.chart j (M.value v))).mp
  filter_upwards [he,(hc.tendsto u).eventually hl] with v hv hl
  exact ⟨hj _,by rw [hv,hl]⟩

end ZilberPink.Coordinates.ProjectiveModel
