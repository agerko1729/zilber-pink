import ZilberPink.SeparatedSpectrumWitness
import ZilberPink.ProjectionMotionCriterion

/-!
# Reduction of universal trace integrality to separated equations and isolated poles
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

def Test : Prop :=
  ∀ (P : Finset ℂ) (r : ℕ) (V : Variation (model P) r) (x : punctured P)
    (d : Fin r → ℤ) (l b : ℕ) (a : Vec (size d l b 0)),
    Eligible V x d l b a → IntegralSpectra P (coeff (primary d l b 0) a)

theorem omission_of_test (hi : AlgebraicIsolatedPoles) (h : Test)
    (hz : 0 ∈ P) (ho : 1 ∈ P) (hr : ¬ RankBound P 1) : OmissionTest P := by
  apply (omissionTest_iff_adjoints P).mpr
  rintro r V ⟨hw,hf,D,hC⟩
  let x := defaultMark P
  have hd : V.monodromyDimension (ClosedFamily.mark x) = r :=
    D.rank_eq.symm.trans (V.rank_eq_of_loop_trace D.moving.variation (ClosedFamily.mark x) (hC _)).symm
  obtain ⟨d,b,a,σ,Q,U,y,⟨A⟩,hn,hq,_,hu⟩ :=
    exists_separated hi hz ho hr (defaultMark_algebraic P) hw hf hd
  have ht := h Q r U y d P.card b _ hu
  rw [hq,coeff_act] at ht
  exact (omitsDisks_iff_spectra A hn.fitted.logarithmicEnds (analytic_image hn)).mpr (integral_of_image σ ht)

theorem integral_iff_separated : IntegralConjugateTraces ↔ AlgebraicIsolatedPoles ∧ Test := by
  constructor
  · intro h
    exact ⟨(traceTest_iff_integral.mpr h).isolatedPoles,fun P r V _ d _ _ _ he =>
      h P r V _ d he.realized he.normal⟩
  rintro ⟨hi,h⟩
  exact traceTest_iff_integral.mp (exceptionalTraceTest_iff_rank_ge_two.mpr
    (fun _ hp hr => omission_of_test hi h hp.1 hp.2.1 hr))

end
end ZilberPink.ScottMotion.SeparatedSpectrum
