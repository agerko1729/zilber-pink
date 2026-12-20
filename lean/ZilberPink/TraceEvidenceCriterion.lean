import ZilberPink.TraceEvidenceExact
import ZilberPink.SpinGlobalCriterion

/-!
# A test for all conjugate traces using the original equation on ordinary segments
-/

namespace ZilberPink.Fuchsian.Infinitesimal.TraceEvidence

open Filter Function Set Metric PathCover Coordinates DiskFlow Matrix
open scoped Topology Matrix.Norms.Frobenius
noncomputable section
variable {r : ℕ} {P : Finset ℂ} {A B F U : ℂ → Mat r}

open Equations.Filtered PlaneVariation ScottMotion TubeModel LogDegree
variable {V : Variation (AffineLine.model P) r} {x : punctured P} {d : Fin r → ℤ}

namespace Net

variable (N : Net P A x)

def Passes : Prop := ∀ δ : ArithmeticDerivation, N.SmallErrors (arithVel δ A)

theorem passes_iff_omitsDisks (R : Realization V A) (hA : LogarithmicEnds P A) :
    N.Passes ↔ OmitsDisks V x := by
  rw [omitsDisks_iff_solutions R hA]
  exact forall_congr' fun δ => N.smallErrors_iff_solution (fun _ ht => R.analytic_connection ht)
    (fun _ ht => arithVel_analytic δ (R.regular_of_logarithmicEnds hA) ht)

theorem passes_iff_integral (R : Realization V A) (hA : NormalSplit P A d) :
    N.Passes ↔ IntegralSpectra P A :=
  (N.passes_iff_omitsDisks R hA.fitted.logarithmicEnds).trans
    (omitsDisks_iff_spectra R hA.fitted.logarithmicEnds (analytic_image hA))

theorem passes_iff_periods (R : Realization V A) (hA : LogarithmicEnds P A) :
    N.Passes ↔ ∀ (δ : ArithmeticDerivation) (θ : Module.Dual ℂ (N.Edge → Mat r)),
      (∀ v, θ (N.boundary v) = 0) → θ (N.moments (arithVel δ A)) = 0 := by
  rw [N.passes_iff_omitsDisks R hA,omitsDisks_iff_solutions R hA]
  refine forall_congr' fun δ => ?_
  rw [N.solution_iff_moments (fun _ ht => R.analytic_connection ht)
    (fun _ ht => arithVel_analytic δ (R.regular_of_logarithmicEnds hA) ht)]
  refine ⟨fun ⟨v,hv⟩ θ h => hv ▸ h v,fun h => ?_⟩
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
  exact fun θ hθ => h θ fun v => (Submodule.mem_dualAnnihilator θ).mp hθ _ ⟨v,rfl⟩

theorem obstruction (R : Realization V A) (hA : NormalSplit P A d) (hn : ¬ IntegralSpectra P A) :
    ∃ δ : ArithmeticDerivation, ∃ ε : ℝ, 0 < ε ∧
      ∀ G : N.Grid (arithVel δ A), ∃ e, ε ≤ G.mass e := by
  have h := mt (N.passes_iff_integral R hA).mp hn
  unfold Passes SmallErrors at h
  push Not at h
  exact h

end Net

/-- One ordinary network and one logarithmic equation per variation suffice. -/
def NetworkTest : Prop := ∀ (P : Finset ℂ) (r : ℕ) (V : Variation (AffineLine.model P) r),
  ∃ (A : ℂ → Mat r) (x : punctured P) (N : Net P A x),
    Nonempty (Realization V A) ∧ LogarithmicEnds P A ∧ N.Passes

theorem network_iff_integral : NetworkTest ↔ IntegralConjugateTraces := by
  constructor
  · rintro h P r V A d ⟨R⟩ hn
    obtain ⟨A',x,N,⟨R'⟩,hn',h⟩ := h P r V
    exact (omitsDisks_iff_spectra R hn.fitted.logarithmicEnds (analytic_image hn)).mp
      ((N.passes_iff_omitsDisks R' hn').mp h)
  intro h P r V
  let x := defaultMark P
  obtain ⟨d,v,R,_,_,_,_,hn,_⟩ := Equations.filtered_presentation V x
  obtain ⟨N⟩ := exists_net (fun _ ht => R.analytic_connection ht) x
  exact ⟨_,x,N,⟨R⟩,hn.fitted.logarithmicEnds,(N.passes_iff_integral R hn).mpr (h P r V _ d ⟨R⟩ hn)⟩

theorem analyticZilberPink_iff_rational_of_network (h : NetworkTest) :
    AnalyticZilberPink ↔ RationalPointTest :=
  analyticZilberPink_iff_rational_of_integral_traces (network_iff_integral.mp h)

end
end ZilberPink.Fuchsian.Infinitesimal.TraceEvidence
