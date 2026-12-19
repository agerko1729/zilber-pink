import ZilberPink.YGWeakFlux
import ZilberPink.YDVariationLimit

/-!
# From local second variation to global flux

The twice continuously differentiable approximations may be chosen independently
in each chart. Their derivatives need not converge.
-/

namespace ZilberPink.Energy.PlaneAtlas

open Set Filter Function MeasureTheory
open scoped ContDiff Topology

variable {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
  {A : PlaneAtlas Ω} {e : Ω → ℝ}

theorem exists_flux_of_sign (he : A.Regular e) (he' : ∀ x, 0 < e x)
    (h : ∀ (i : Ω) (q : ℂ → ℝ), ContDiff ℝ ∞ q → HasCompactSupport q → tsupport q ⊆ (A.chart i).domain →
      (∀ z, 0 ≤ q z) → (∫ z, fderiv ℝ q z (gradient (Weak.reciprocal ∘ e ∘ (A.chart i).lift) z)) ≤ 0) :
    ∃ ν, A.WeakFlux e ν := by
  refine exists_weakFlux he he' fun i => ?_
  have hr : A.Regular (Weak.reciprocal ∘ e) := he.comp fun x => contDiffAt_const.div contDiffAt_id (he' x).ne'
  exact Weak.exists_laplacian (A.chart i).open_domain (hr i) (h i)

theorem exists_flux_of_variation_limit (he : A.Regular e) (he' : ∀ x, 0 < e x)
    (h : ∀ i, ∃ E : ℕ → ℂ → ℝ, (∀ n, Measurable (E n)) ∧
      (∀ n z, z ∈ (A.chart i).domain → 0 < E n z ∧ ContDiffAt ℝ 2 (E n) z ∧
        2 * (Weak.partialDeriv 1 (E n) z ^ 2 + Weak.partialDeriv Complex.I (E n) z ^ 2) ≤ E n z * Weak.lap (E n) z) ∧
      (∀ z ∈ (A.chart i).domain, Tendsto (fun n => E n z) atTop (𝓝 (e ((A.chart i).lift z))))) :
    ∃ ν, A.WeakFlux e ν := by
  refine exists_weakFlux he he' fun i => ?_
  obtain ⟨E,hm,hv,ht⟩ := h i
  obtain ⟨m,hl,_⟩ := Weak.flux_of_variation_limit (A.chart i).open_domain (he i)
    (he.continuous.comp (A.chart i).cont).measurable (fun _ _ => he' _) hm (fun n z hz => (hv n z hz).1)
    (fun n z hz => (hv n z hz).2.1) (fun n z hz => (hv n z hz).2.2) ht
  exact ⟨m,hl⟩

end ZilberPink.Energy.PlaneAtlas
