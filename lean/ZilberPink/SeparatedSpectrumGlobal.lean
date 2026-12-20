import ZilberPink.SeparatedSpectrumModel

/-!
# A single set of ordinary readings on arithmetic coefficient models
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

/-- Model the arithmetic closure of the unmarked coefficients of a
realized normalized equation. Take ordinary spectra only at algebraic
tuples on that model. No realization at a test tuple is assumed. -/
def arithmeticValues : Set ℂ :=
  {z | ∃ P : Finset ℂ, 0 ∈ P ∧ 1 ∈ P ∧ ¬ RankBound P 1 ∧
    ∃ (r : ℕ) (V : Variation (model P) r), V ∈ adjointList P r ∧
      ∃ (d : Fin r → ℤ) (b : ℕ) (p : Vec (size d P.card b 0+r*r)),
        BasedPresentation (primary d P.card b 0) (polesOf d P.card b 0) V (defaultMark P) p ∧
        ∃ (M : SpectrumModel (base _ _ p) (poleSlot d P.card b) (defaultMark P).val) (t : M.T.M.Points),
          (∀ i, IsAlgebraic ℚ (M.tuple t i)) ∧ z ∈ M.values (coeff (primary d P.card b 0)) t}

theorem arithmeticValues_integral (h : IntegralConjugateTraces) :
    arithmeticValues ⊆ range (fun n : ℤ => (n:ℂ)) := by
  rintro a ⟨P,_,_,_,r,V,_,d,b,p,hp,M,t,_,ha⟩
  obtain ⟨R,_⟩ := hp.realized
  have ht := h _ _ V _ d ⟨R⟩ hp.normal
  rw [model_spectrum M hp.distinct hp.poles hp.denominator ht t,← bettiSpectrum_eq R] at ha
  exact bettiSpectrum_integral V _ ha

theorem integral_of_omission {K : Set ℂ} (hK : IsClosed K) (hs : arithmeticValues ⊆ K)
    (hn : ∀ m : ℤ, ¬ FillsDisk K (m:ℂ)) : IntegralConjugateTraces := by
  apply traceTest_iff_integral.mp
  apply exceptionalTraceTest_iff_rank_ge_two.mpr
  intro P hp hr r V hV
  let x := defaultMark P
  have hx := defaultMark_algebraic P
  obtain ⟨d,Y,Z,T,e,b,L,N,n,C,S,hS,H⟩ := exists_hodge_chart V x hx (0 : Vec 0)
  letI := hS
  let p := unmark N (pack (allData Y (numbered P) b Z T (0 : Vec 0)) L)
  let u := base (size d P.card b 0) r p
  let W := primary d P.card b 0
  let π := poleSlot d P.card b
  have hb : BasedPresentation W (fun t => t ∘ π) V x p := H.based
  obtain ⟨R,_⟩ := hb.realized
  have he : Finset.univ.image (u ∘ π) = P := hb.poles
  obtain ⟨M⟩ := exists_spectrumModel (p:=u) (π:=π) hx hb.distinct (by rw [he];exact x.property)
  have hv (t : M.T.M.Points) (ha : ∀ i, IsAlgebraic ℚ (M.tuple t i)) : M.values (coeff W) t ⊆ K :=
    fun _ hz => hs ⟨P,hp.1,hp.2.1,hr,r,V,hV,d,b,p,hb,M,t,ha,hz⟩
  have hγ (γ : Path x x) : ¬ FillsDisk K (reading W γ u) := by
    have h : reading W γ u ∈ bettiSpectrum V x := by
      rw [bettiSpectrum_eq R];exact ⟨x,γ,rfl,rfl⟩
    obtain ⟨m,hm⟩ := bettiSpectrum_integral V x h
    rw [← hm];exact hn m
  have h := model_omission M hb.distinct he hb.denominator hK hv hγ
  have ht := h.integral hx hb.distinct he hb.denominator hb.normal R
  exact omitsDisks_iff_readings.mp
    ((omitsDisks_iff_spectra R hb.normal.fitted.logarithmicEnds (analytic_image hb.normal)).mpr ht)

theorem integral_iff_arithmeticValues_real : IntegralConjugateTraces ↔ ∀ a ∈ arithmeticValues, a.im = 0 := by
  constructor
  · intro h a ha
    obtain ⟨n,rfl⟩ := arithmeticValues_integral h ha
    exact Complex.intCast_im n
  intro h
  apply integral_of_omission (K:={a | a.im = 0}) (isClosed_eq Complex.continuous_im continuous_const) h
  intro n hf
  apply hf.uncountable_im
  apply (countable_singleton (0 : ℝ)).mono
  rintro _ ⟨z,hz,rfl⟩
  exact hz

theorem integral_iff_arithmeticValues : IntegralConjugateTraces ↔
    arithmeticValues ⊆ range (fun n : ℤ => (n:ℂ)) := by
  refine ⟨arithmeticValues_integral,fun h => integral_iff_arithmeticValues_real.mpr ?_⟩
  intro a ha
  obtain ⟨n,rfl⟩ := h ha
  exact Complex.intCast_im n

theorem analyticZilberPink_iff_rational_of_real (h : ∀ a ∈ arithmeticValues, a.im = 0) :
    AnalyticZilberPink ↔ RationalPointTest :=
  analyticZilberPink_iff_rational_of_integral_traces (integral_iff_arithmeticValues_real.mpr h)

end
end ZilberPink.ScottMotion.SeparatedSpectrum
