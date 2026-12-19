import ZilberPink.NPOpen
import ZilberPink.PlotLift

/-!
# Maximum over a finite fiber

At a local maximum of the fiber maximum, choose one
maximizing point and a holomorphic section through it.
Local constancy along this section forces local constancy
of the fiber maximum with the same harmonic perturbation.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set Filter
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n d : ℕ} (M : ProjectiveModel X n)

/-- The strong maximum principle for holomorphic curves
in the indicated subset, with harmonic perturbations. -/
def PlotMaximum (Y : Set X) (u : X → ℝ) : Prop :=
  ∀ f : Vec 1 → X, M.Plot f → (∀ᶠ t in 𝓝 0, f t ∈ Y) → ∀ b : Vec 1 → ℂ, AnalyticAt ℂ b 0 →
    IsLocalMax (fun t => u (f t) + (b t).re) 0 → ∀ᶠ t in 𝓝 0, u (f t) + (b t).re = u (f 0) + (b 0).re

namespace NormalizationOpen

variable {M} {Y : Subvariety X} (A : M.NormalizationOpen Y d)

theorem exists_fiberMaximum (u : X → ℝ) : ∃ v : Vec d → ℝ,
    ∀ t, MvPolynomial.eval t A.p ≠ 0 → IsGreatest (u '' A.fiber t) (v t) := by
  classical
  have h (t : Vec d) : ∃ c : ℝ, MvPolynomial.eval t A.p ≠ 0 → IsGreatest (u '' A.fiber t) c := by
    by_cases hn : MvPolynomial.eval t A.p = 0
    · exact ⟨0, fun ht => (ht hn).elim⟩
    obtain ⟨x, hx⟩ := A.nonempty t hn
    let K := (A.finite t).toFinset
    obtain ⟨y, hy, hmax⟩ := K.exists_max_image u ⟨x, (A.finite t).mem_toFinset.mpr hx⟩
    refine ⟨u y, fun _ => ⟨⟨y, (A.finite t).mem_toFinset.mp hy, rfl⟩, ?_⟩⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hmax z ((A.finite t).mem_toFinset.mpr hz)
  choose v hv using h
  exact ⟨v, hv⟩

variable {u : X → ℝ} {v : Vec d → ℝ} (hv : ∀ t, MvPolynomial.eval t A.p ≠ 0 → IsGreatest (u '' A.fiber t) (v t))

include hv

theorem continuousAt_maximum (hc : Continuous (u ∘ M.value)) {t : Vec d} (ht : MvPolynomial.eval t A.p ≠ 0) :
    ContinuousAt v t := by
  have hn := A.p.continuous_eval.continuousAt.eventually_ne ht
  apply tendsto_order.mpr
  constructor
  · intro c hlt
    obtain ⟨x, hx, he⟩ := (hv t ht).1
    obtain ⟨g, hg, _, hgc, hl⟩ := A.lift ht x hx
    have hc' : ContinuousAt (u ∘ g) t := hc.continuousAt.comp hgc
    have hm : c < (u ∘ g) t := by rwa [Function.comp_apply, hg, he]
    filter_upwards [hn, hl, hc'.tendsto.eventually (lt_mem_nhds hm)] with w hw hgw hu
    exact hu.trans_le ((hv w hw).2 ⟨_, hgw, rfl⟩)
  intro c hlt
  have h (x) (hx : x ∈ A.fiber t) : M.Near x (fun z => u z < c) := by
    have hh := ((hv t ht).2 ⟨x, hx, rfl⟩).trans_lt hlt
    exact (M.eventually_point_iff x (fun w => u (M.value w) < c)).mp
      ((hc.tendsto (M.point x)).eventually (gt_mem_nhds hh))
  filter_upwards [hn, A.upper ht h] with w hw hw'
  obtain ⟨y, hy, he⟩ := (hv w hw).1
  rw [← he]
  exact hw' _ hy

theorem plot_maximum (h : M.PlotMaximum (Y : Set X) u) {q : Vec 1 → Vec d}
    (hq : AnalyticAt ℂ q 0) (ht : MvPolynomial.eval (q 0) A.p ≠ 0)
    {b : Vec 1 → ℂ} (hb : AnalyticAt ℂ b 0) (hm : IsLocalMax (fun t => v (q t) + (b t).re) 0) :
    ∀ᶠ t in 𝓝 0, v (q t) + (b t).re = v (q 0) + (b 0).re := by
  obtain ⟨x, hx, he⟩ := (hv _ ht).1
  obtain ⟨g, hg, hplot, _, hl⟩ := A.lift ht x hx
  have hnear := hq.continuousAt.tendsto.eventually (hl.and (A.p.continuous_eval.continuousAt.eventually_ne ht))
  have h₀ : u ((g ∘ q) 0) = v (q 0) := by rw [Function.comp_apply, hg, he]
  have hle : ∀ᶠ t in 𝓝 0, u ((g ∘ q) t) + (b t).re ≤ v (q t) + (b t).re :=
    hnear.mono fun t ht => add_le_add ((hv _ ht.2).2 ⟨_, ht.1, rfl⟩) le_rfl
  have hh : IsLocalMax (fun t => u ((g ∘ q) t) + (b t).re) 0 := by
    filter_upwards [hle, hm] with t hl ht
    rw [h₀]
    exact hl.trans ht
  have heq := h _ (hplot.comp_at hq) (hnear.mono fun _ ht => A.lands _ ht.1) _ hb hh
  filter_upwards [hm, hle, heq] with t ht hl he
  rw [he, h₀] at hl
  exact le_antisymm ht hl

theorem curve_maximum (h : M.PlotMaximum (Y : Set X) u) {q : ℂ → Vec d} {z : ℂ}
    (hq : AnalyticAt ℂ q z) (ht : MvPolynomial.eval (q z) A.p ≠ 0)
    {b : ℂ → ℂ} (hb : AnalyticAt ℂ b z) (hm : IsLocalMax (fun t => v (q t) + (b t).re) z) :
    ∀ᶠ t in 𝓝 z, v (q t) + (b t).re = v (q z) + (b z).re := by
  let a := fun t : Vec 1 => z + t 0
  let c := fun (w : ℂ) (_ : Fin 1) => w - z
  have ha₀ : a 0 = z := add_zero _
  have hc₀ : c z = 0 := funext fun _ => sub_self z
  have ha : AnalyticAt ℂ a 0 := analyticAt_const.fun_add (analyticAt_pi_iff.mp analyticAt_id _)
  have hc : Tendsto c (𝓝 z) (𝓝 0) := by
    have hh : Continuous c := continuous_pi fun _ => continuous_id.sub continuous_const
    simpa only [hc₀] using hh.tendsto z
  have he : IsLocalMax (fun t => v ((q ∘ a) t) + ((b ∘ a) t).re) 0 := by
    have ht' : Tendsto a (𝓝 0) (𝓝 z) := by simpa only [ha₀] using ha.continuousAt.tendsto
    filter_upwards [ht'.eventually hm] with t h
    simpa only [Function.comp_apply, ha₀] using h
  have hh := A.plot_maximum hv h (hq.comp_of_eq ha ha₀) (by simpa only [Function.comp_apply, ha₀] using ht)
    (hb.comp_of_eq ha ha₀) he
  filter_upwards [hc.eventually hh] with t ht
  have ih : a (c t) = t := by simp [a, c]
  simpa only [Function.comp_apply, ha₀, ih] using ht

end NormalizationOpen
end ZilberPink.Coordinates.ProjectiveModel
