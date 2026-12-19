import ZilberPink.UpperChartsConnection
import ZilberPink.BaseDeRham
import ZilberPink.PeriodFrame

/-!
# The arithmetic de Rham frame of a local Legendre system
-/

namespace ZilberPink.Coordinates

open Filter Set
open scoped Topology
noncomputable section

namespace UpperCharts

variable {d n : ℕ} {w : Vec d → Vec n} {q : Vec d → ℂ} {f : ℂ → Vec 2}

theorem nonempty_deRham (hw : AnalyticAt ℂ w 0) (hq : RegularOverAlgebraics w q)
    (h₀ : q 0 ≠ 0) (h₁ : q 0 ≠ 1) (hf : AnalyticAt ℂ f (q 0))
    (hd : (legendreFrame f (q 0)).det ≠ 0) (ho : ∀ᶠ t in 𝓝 0, LegendreODE f (q t)) :
    Nonempty (BaseDeRham w (fun t => (legendreFrame f (q t))⁻¹) (legendreFrame f ∘ q)) := by
  let S := legendreFrame f ∘ q
  let c := fun t => (S t)⁻¹
  have hqa := hq.analyticAt hw
  have ha : ∀ i j, AnalyticAt ℂ (fun t => S t i j) 0 :=
    fun i j => (analytic_legendreFrame hf i j).comp hqa
  have he : ∀ᶠ t in 𝓝 0, c t * S t = 1 :=
    ((analytic_det_frame ha).continuousAt.eventually_ne hd).mono fun _ ht =>
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ht)
  obtain ⟨β,hβ,hb⟩ := hq.coframe hw
  let Γ := fun t k => β t k • system (q t)
  change Nonempty (BaseDeRham w c S)
  refine ⟨⟨Γ,?_,fun k i j => (hβ k).mul (regular_system hw.continuousAt hq h₀ h₁ i j),?_⟩⟩
  · intro i j
    have h : RegularOverAlgebraics w (fun _ => (1 : Mat 2) i j) := by
      by_cases e : i = j <;> simp only [Matrix.one_apply,e,↓reduceIte]
      · simpa using RegularOverAlgebraics.integerConstant (g := w) 1
      · simpa using RegularOverAlgebraics.integerConstant (g := w) 0
    exact h.congr (he.mono fun _ ht => congrArg (fun T : Mat 2 => T i j) ht.symm)
  have hdiff (B : Vec d → Mat 2) (hh : ∀ i j, AnalyticAt ℂ (fun t => B t i j) 0) :
      ∀ᶠ t in 𝓝 0, ∀ i j, DifferentiableAt ℂ (fun s => B s i j) t :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      (hh i j).eventually_analyticAt.mono fun _ h => h.differentiableAt
  filter_upwards [ho,he.eventually_nhds,hb,hdiff S ha,hdiff c (analytic_inverse_frame ha hd),
    hqa.eventually_analyticAt,hqa.continuousAt.tendsto.eventually hf.eventually_analyticAt,
    hqa.continuousAt.eventually_ne h₀,hqa.continuousAt.eventually_ne h₁] with t hot het hbt hSt hct hqt hft ht₀ ht₁ v
  apply derivative_inverse_solution hSt hct het
  have h := derivative_legendreFrame hqt.differentiableAt hft hot ht₀ ht₁ v
  rw [hbt v,Finset.sum_smul] at h
  simpa only [Γ,S,Function.comp_apply,smul_smul] using h

end UpperCharts

end
end ZilberPink.Coordinates
