import ZilberPink.SeparatedSpectrumAlgebraic

/-!
# Realness on algebraic equations around a potentially non-separated center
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

def RealSamples (W : Slots d l → Ring h) (x : punctured P) (u : Vec h) : Prop :=
  ∃ S, DetectsTraces x r S ∧ ∀ γ ∈ S,
    ∀ᶠ t in 𝓝 u, Specialization.Specializes u t → (∀ i, IsAlgebraic ℚ (t i)) → (reading W γ t).im = 0

theorem samples_iff_integral (hx : IsAlgebraic ℚ x.val)
    (hi : Injective (u ∘ s)) (he : Finset.univ.image (u ∘ s) = P)
    (hd : scalarPart (basis W u) = polePolynomial P)
    (hn : NormalSplit P (coeff W u) d) (R : Realization V (coeff W u)) :
    RealSamples W x u ↔ IntegralSpectra P (coeff W u) := by
  constructor
  · rintro ⟨S,hS,hs⟩
    have ht : LocalTest W x u := by
      refine ⟨S,hS,fun γ hγ => .of_real ?_⟩
      filter_upwards [real_near_of_algebraic (analytic_reading hd γ) (hs γ hγ)] with t ht he
      exact ht (mem_parameterClosure.mp he.1)
    exact ht.integral hx hi he hd hn R
  intro h
  obtain ⟨S,hS,hs⟩ := localTest_of_integral (x:=x) h hi he
  refine ⟨S,hS,fun γ hγ => ?_⟩
  have hc : reading W γ u ∈ range (fun m : ℤ => (m:ℂ)) := by
    apply bettiSpectrum_integral V x
    rw [bettiSpectrum_eq R]
    exact ⟨x,γ,rfl,rfl⟩
  obtain ⟨m,hm⟩ := hc
  filter_upwards [(hs γ hγ).constant (analytic_reading hd γ)] with t ht he _
  rw [ht he,← hm]
  exact Complex.intCast_im m

def HasRealSamples (V : Variation (model P) r) (x : punctured P) : Prop :=
  ∃ (d : Fin r → ℤ) (b : ℕ) (p : Vec (size d P.card b 0+r*r)),
    BasedPresentation (primary d P.card b 0) (polesOf d P.card b 0) V x p ∧
      RealSamples (primary d P.card b 0) x (base _ _ p)

theorem hasRealSamples_iff (hx : IsAlgebraic ℚ x.val) : HasRealSamples V x ↔ OmitsDisks V x := by
  have hh (d : Fin r → ℤ) (b : ℕ) (p : Vec (size d P.card b 0+r*r))
      (hp : BasedPresentation (primary d P.card b 0) (polesOf d P.card b 0) V x p) :
      RealSamples (primary d P.card b 0) x (base _ _ p) ↔ OmitsDisks V x := by
    obtain ⟨R,_⟩ := hp.realized
    exact (samples_iff_integral (s:=poleSlot d P.card b) hx hp.distinct hp.poles hp.denominator hp.normal R).trans
      (omitsDisks_iff_spectra R hp.normal.fitted.logarithmicEnds (analytic_image hp.normal)).symm
  constructor
  · rintro ⟨d,b,p,hp,h⟩
    exact (hh d b p hp).mp h
  intro h
  obtain ⟨d,Y,Z,T,e,b,L,N,n,C,S,hS,H⟩ := exists_hodge_chart V x hx (0 : Vec 0)
  letI := hS
  exact ⟨d,b,_,H.based,(hh _ _ _ H.based).mpr h⟩

/-- Only algebraic coefficient samples are tested. The central
configuration and its realized equation can be transcendental. -/
def UniversalSampleTest : Prop :=
  ∀ (P : Finset ℂ), 0 ∈ P → 1 ∈ P → ¬ RankBound P 1 →
    ∀ r, ∀ V ∈ adjointList P r, HasRealSamples V (defaultMark P)

theorem integral_iff_samples : IntegralConjugateTraces ↔ UniversalSampleTest := by
  constructor
  · intro h P _ _ _ r V _
    have hh := traceTest_iff_all.mp (traceTest_iff_integral.mpr h) P
    exact (hasRealSamples_iff (defaultMark_algebraic P)).mpr (hh.omits V _)
  intro h
  apply traceTest_iff_integral.mp
  apply exceptionalTraceTest_iff_rank_ge_two.mpr
  intro P hp hr r V hV
  exact omitsDisks_iff_readings.mp ((hasRealSamples_iff (defaultMark_algebraic P)).mp
    (h P hp.1 hp.2.1 hr r V hV))

theorem analyticZilberPink_iff_rational_of_samples (ht : UniversalSampleTest) :
    AnalyticZilberPink ↔ RationalPointTest :=
  analyticZilberPink_iff_rational_of_integral_traces (integral_iff_samples.mpr ht)

end
end ZilberPink.ScottMotion.SeparatedSpectrum
