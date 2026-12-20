import ZilberPink.SeparatedSpectrumArithmetic

/-!
# One separated equation per representative character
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
