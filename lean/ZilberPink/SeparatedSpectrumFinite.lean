import ZilberPink.SeparatedSpectrumCriterion
import ZilberPink.SeparatedSpectrumPower
import ZilberPink.SeparatedSpectrumInterval
import ZilberPink.SeparatedSpectrumGerm

/-!
# One separated equation per representative character
-/

/-!
## A one-sided real test on separated specializations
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

open Separation
variable {f : Vec h → ℂ}

/-- In every sufficiently short initial interval, some positive
increments are missing on a set of positive outer measure. -/
def OneSided (u : Vec h) (f : Vec h → ℂ) : Prop :=
  ∃ K : Set ℝ, ¬ FillsInterval K ∧ ∀ᶠ t in 𝓝 u, SeparatedOn (parameterClosure u) t →
    ∀ b ∈ Ioo (0:ℝ) 1, f t - f u = (b:ℂ) → b ∈ K

theorem OneSided.of_countable {K : Set ℂ} (hK : K.Countable)
    (hf : ∀ᶠ t in 𝓝 u, SeparatedOn (parameterClosure u) t →
      ∀ b ∈ Ioo (0:ℝ) 1, f t - f u = (b:ℂ) → f t ∈ K) : OneSided u f := by
  let g := fun t : ℂ => (t - f u).re
  refine ⟨g '' K,fun h => h.uncountable (hK.image g),?_⟩
  filter_upwards [hf] with t ht hs b hb he
  exact ⟨f t,ht hs b hb he,by simp only [g,he,Complex.ofReal_re]⟩

theorem OneSided.constant (ht : OneSided u f) (hs : SeparatedOn (parameterClosure u) u)
    (ha : AnalyticAt ℂ f u) : ∀ᶠ t in 𝓝 u, Specialization.Specializes u t → f t = f u := by
  obtain ⟨K,hK,ht⟩ := ht
  obtain ⟨k,⟨C⟩⟩ := Specialization.exists_chart u
  have hc : ∀ᶠ t in 𝓝 0, (f ∘ C.g) t = (f ∘ C.g) 0 := by
    by_contra hn
    obtain ⟨m,p,hm,hp,h₀,he⟩ := ray_of_nonconstant (ha.comp_of_eq C.analytic C.center) hn
    let v := C.g ∘ p
    have hv : AnalyticAt ℂ v 0 := C.analytic.comp_of_eq hp h₀
    have hc : v 0 = u := by rw [show v 0 = C.g (p 0) from rfl,h₀,C.center]
    have h₁ : Tendsto p (𝓝 0) (𝓝 0) := by simpa only [h₀] using hp.continuousAt.tendsto
    have h₂ : Tendsto v (𝓝 0) (𝓝 u) := by simpa only [hc] using hv.continuousAt.tendsto
    have hh : SeparatedOn (parameterClosure u) (v 0) := by rwa [hc]
    apply hK
    apply hh.power_fills_interval hv hm
    filter_upwards [he,h₁.eventually C.lands,h₂.eventually ht] with t he hl ht
    simp only [Function.comp_apply,C.center] at he
    exact ⟨mem_parameterClosure.mpr hl,fun h b hb e => ht h b hb (he.trans e)⟩
  have hr : Tendsto (retract C) (𝓝 u) (𝓝 0) := by
    have he : retract C u = 0 := sub_self _
    exact he ▸ (retract_continuous C).tendsto u
  filter_upwards [hr.eventually hc,C.recover] with t ht he hh
  have hrec : C.g (retract C t) = t := he hh
  simpa only [Function.comp_apply,hrec,C.center] using ht

theorem OneSided.omission (ht : OneSided u f) (hs : SeparatedOn (parameterClosure u) u)
    (ha : AnalyticAt ℂ f u) : LocalOmission u f := by
  refine ⟨{f u},isClosed_singleton,fun h => h.uncountable_im ((countable_singleton _).image Complex.im),?_⟩
  filter_upwards [ht.constant hs ha] with t ht he
  exact ht (mem_parameterClosure.mp he.1)

end
end ZilberPink.ScottMotion.SeparatedSpectrum

/-!
## Testing only positive real increments of finite ordinary trace readings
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

open TubeModel Separation

theorem Eligible.reading_integral {b : ℕ} {a : Vec (size d l b 0)} (he : Eligible V x d l b a)
    (γ : Path x x) : reading (primary d l b 0) γ a ∈ range (fun m : ℤ => (m:ℂ)) := by
  apply bettiSpectrum_integral V x
  rw [bettiSpectrum_eq he.realized.some]
  exact ⟨x,γ,rfl,rfl⟩

def IntervalTest : Prop :=
  ∀ (P : Finset ℂ) (r : ℕ) (V : Variation (model P) r) (x : punctured P)
    (d : Fin r → ℤ) (l b : ℕ) (a : Vec (size d l b 0)),
    Eligible V x d l b a → ∃ S, DetectsTraces x r S ∧ ∀ γ ∈ S, OneSided a (reading (primary d l b 0) γ)

/-- This condition tests only real values strictly between the original
integer reading and the next integer. It places no bound on degrees or
heights, and requires nothing of readings off that interval. -/
def AlgebraicIntervalTest : Prop :=
  ∀ (P : Finset ℂ) (r : ℕ) (V : Variation (model P) r) (x : punctured P)
    (d : Fin r → ℤ) (l b : ℕ) (a : Vec (size d l b 0)),
    Eligible V x d l b a → ∃ S, DetectsTraces x r S ∧ ∀ γ ∈ S,
      ∀ᶠ t in 𝓝 a, SeparatedOn (parameterClosure a) t → ∀ q ∈ Ioo (0:ℝ) 1,
        reading (primary d l b 0) γ t - reading (primary d l b 0) γ a = (q:ℂ) →
          IsAlgebraic ℚ (reading (primary d l b 0) γ t)

theorem LocalTraceTest.algebraic_interval (ht : LocalTraceTest) : AlgebraicIntervalTest := by
  intro P r V x d l b a he
  obtain ⟨S,hS,hs⟩ := ht _ _ V x _ _ _ _ he
  refine ⟨S,hS,fun γ hγ => ?_⟩
  filter_upwards [(hs γ hγ).constant (analytic_reading he.denominator γ)] with t ht hh q hq h
  rw [ht (mem_parameterClosure.mp hh.1),sub_self] at h
  exact ((Complex.ofReal_ne_zero.mpr hq.1.ne') h.symm).elim

theorem AlgebraicIntervalTest.interval (ht : AlgebraicIntervalTest) : IntervalTest := by
  intro P r V x d l b a he
  obtain ⟨S,hS,hs⟩ := ht _ _ V x _ _ _ _ he
  exact ⟨S,hS,fun γ hγ => .of_countable (Algebraic.countable ℚ ℂ) (hs γ hγ)⟩

theorem IntervalTest.omission (ht : IntervalTest) : LocalTraceTest := by
  intro P r V x d l b a he
  obtain ⟨S,hS,hs⟩ := ht _ _ V x _ _ _ _ he
  exact ⟨S,hS,fun γ hγ => (hs γ hγ).omission he.separated (analytic_reading he.denominator γ)⟩

theorem integral_iff_interval : IntegralConjugateTraces ↔ AlgebraicIsolatedPoles ∧ IntervalTest := by
  rw [integral_iff_local]
  exact and_congr_right fun _ => ⟨fun h => h.algebraic_interval.interval,IntervalTest.omission⟩

theorem integral_iff_algebraic_interval : IntegralConjugateTraces ↔ AlgebraicIsolatedPoles ∧ AlgebraicIntervalTest := by
  rw [integral_iff_local]
  exact and_congr_right fun _ => ⟨LocalTraceTest.algebraic_interval,fun h => h.interval.omission⟩

theorem analyticZilberPink_iff_rational_of_interval (hi : AlgebraicIsolatedPoles) (ht : IntervalTest) :
    AnalyticZilberPink ↔ RationalPointTest :=
  analyticZilberPink_iff_rational hi ht.omission

end
end ZilberPink.ScottMotion.SeparatedSpectrum

/-! ## Equations for the representative characters -/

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

def systems (P : Finset ℂ) (r : ℕ) : Set (Variation (model P) r) :=
  {V | ∃ (x : punctured P) (d : Fin r → ℤ) (l b : ℕ) (a : Vec (size d l b 0)), Eligible V x d l b a}

def representatives (P : Finset ℂ) (r : ℕ) : Finset (Variation (model P) r) :=
  (finite_representatives (systems P r)).choose

theorem representatives_subset (P : Finset ℂ) (r : ℕ) :
    (representatives P r : Set _) ⊆ systems P r :=
  (finite_representatives _).choose_spec.1

/-- For each fixed puncture set and rank the list is finite.
Only one eligible presentation per representative has to work. -/
def FiniteTest : Prop :=
  ∀ (P : Finset ℂ) (r : ℕ), ∀ V ∈ representatives P r,
    ∃ (x : punctured P) (d : Fin r → ℤ) (l b : ℕ) (a : Vec (size d l b 0)),
      Eligible V x d l b a ∧ ∃ S, DetectsTraces x r S ∧ ∀ γ ∈ S, OneSided a (reading (primary d l b 0) γ)

theorem IntervalTest.finite (ht : IntervalTest) : FiniteTest := by
  intro P r V hV
  obtain ⟨x,d,l,b,a,he⟩ := representatives_subset P r hV
  exact ⟨x,d,l,b,a,he,ht _ _ V x _ _ _ _ he⟩

theorem FiniteTest.test (ht : FiniteTest) : Test := by
  intro P r V x d l b a he
  obtain ⟨W,hW,hw⟩ := (finite_representatives (systems P r)).choose_spec.2 V ⟨x,d,l,b,a,he⟩
  obtain ⟨y,e,k,c,z,hz,S,hS,hs⟩ := ht _ _ W hW
  have hh : LocalTest (primary e k c 0) y z :=
    ⟨S,hS,fun γ hγ => (hs γ hγ).omission hz.separated (analytic_reading hz.denominator γ)⟩
  have hi := hh.integral (s:=poleSlot e k c) hz.ordinary hz.distinct hz.poles hz.denominator hz.normal hz.realized.some
  have hO : OmitsDisks W x :=
    (omitsDisks_iff_spectra hz.realized.some hz.normal.fitted.logarithmicEnds (analytic_image hz.normal)).mpr hi
  have hV : OmitsDisks V x := by
    rw [omitsDisks_iff_readings,hw]
    exact omitsDisks_iff_readings.mp hO
  exact (omitsDisks_iff_spectra he.realized.some he.normal.fitted.logarithmicEnds (analytic_image he.normal)).mp hV

theorem integral_iff_finite : IntegralConjugateTraces ↔ AlgebraicIsolatedPoles ∧ FiniteTest :=
  ⟨fun h => ⟨(integral_iff_interval.mp h).1,(integral_iff_interval.mp h).2.finite⟩,
    fun h => integral_iff_separated.mpr ⟨h.1,h.2.test⟩⟩

theorem analyticZilberPink_iff_rational_of_finite (hi : AlgebraicIsolatedPoles) (ht : FiniteTest) :
    AnalyticZilberPink ↔ RationalPointTest :=
  analyticZilberPink_iff_rational_of_integral_traces (integral_iff_finite.mpr ⟨hi,ht⟩)

end
end ZilberPink.ScottMotion.SeparatedSpectrum
