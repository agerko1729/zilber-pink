import ZilberPink.SeparatedSpectrumCriterion

/-!
# Testing ordinary traces on nearby algebraic equations
-/

namespace ZilberPink.ScottMotion.SeparatedSpectrum

open Set Function Filter Matrix Coordinates PathCover Fuchsian Fuchsian.Infinitesimal
open Equations Equations.Filtered PlaneVariation ConjugateReturn AffineLine
open Energy.Characters LogDegree ArithmeticKernel FrameTuple FreeCoordinates GaugeFamily
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r h l : ℕ} {P Q : Finset ℂ} {x : punctured P}
    {V : Variation (model P) r} {A : ℂ → Mat r}
    {d : Fin r → ℤ} {W : Slots d l → Ring h} {s : Fin l → Fin h} {u : Vec h}

open TubeModel

theorem real_near_of_algebraic {f : Vec h → ℂ} (ha : AnalyticAt ℂ f u)
    (hf : ∀ᶠ t in 𝓝 u, Specialization.Specializes u t → (∀ i, IsAlgebraic ℚ (t i)) → (f t).im = 0) :
    ∀ᶠ t in 𝓝 u, Specialization.Specializes u t → (f t).im = 0 := by
  filter_upwards [ha.eventually_analyticAt,eventually_eventually_nhds.mpr hf] with t ht hf hs
  by_contra hn
  have he := (Complex.continuous_im.continuousAt.comp ht.continuousAt).eventually_ne hn
  obtain ⟨v,⟨hv,hn⟩,ha,h₀⟩ := mem_closure_iff_nhds.mp (Specialization.algebraic_dense t) _ (hf.and he)
  exact hn (hv (fun p hp => h₀ p (hs p hp)) ha)

/-- The variation is given only at the original tuple. The ordinary
equations tested are algebraic specializations in its arithmetic
closure. Their return traces are only required to be real. -/
def AlgebraicSampleTest : Prop :=
  ∀ (P : Finset ℂ) (r : ℕ) (V : Variation (model P) r) (x : punctured P)
    (d : Fin r → ℤ) (l b : ℕ) (a : Vec (size d l b 0)),
    Eligible V x d l b a → ∃ S, DetectsTraces x r S ∧ ∀ γ ∈ S,
      ∀ᶠ t in 𝓝 a, Specialization.Specializes a t → (∀ i, IsAlgebraic ℚ (t i)) →
        (reading (primary d l b 0) γ t).im = 0

theorem AlgebraicSampleTest.real (ht : AlgebraicSampleTest) : LocalRealTest := by
  intro P r V x d l b a he
  obtain ⟨S,hS,hs⟩ := ht _ _ V x _ _ _ _ he
  refine ⟨S,hS,fun γ hγ => ?_⟩
  filter_upwards [real_near_of_algebraic (analytic_reading he.denominator γ) (hs γ hγ)] with t ht he
  exact ht (mem_parameterClosure.mp he.1)

theorem LocalRealTest.samples (ht : LocalRealTest) : AlgebraicSampleTest := by
  intro P r V x d l b a he
  obtain ⟨S,hS,hs⟩ := ht _ _ V x _ _ _ _ he
  refine ⟨S,hS,fun γ hγ => ?_⟩
  have hh := hs γ hγ
  filter_upwards [(LocalOmission.of_real hh).constant (analytic_reading he.denominator γ)] with t ht hv _
  rw [ht hv]
  exact hh.self_of_nhds he.separated

theorem integral_iff_algebraic_samples :
    IntegralConjugateTraces ↔ AlgebraicIsolatedPoles ∧ AlgebraicSampleTest := by
  rw [integral_iff_real]
  exact and_congr_right fun _ => ⟨LocalRealTest.samples,AlgebraicSampleTest.real⟩

end
end ZilberPink.ScottMotion.SeparatedSpectrum
