import ZilberPink.StrataTubeGeneric
import ZilberPink.StrataTubeConjugate

/-!
# The open orbit estimate after changing the coefficient embedding
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open Energy.Characters AffineLine TubeModel

open Fuchsian.Infinitesimal.Equations Fuchsian.Infinitesimal.Equations.Filtered.Exceptional
open LowerDimension
namespace TubeModel

variable {k n l q d : ℕ} {P : Finset ℂ} {w : ℂ} (D : Envelope P w)

open AffinePrincipal MvPolynomial

/-- The polynomial specifies the affine open. Only the coefficients of
this equation are conjugated, never the analytic data of a variation. -/
def UniversalBound (p : PrimeChart.Pol d) : Prop :=
  ∀ (hp : p ≠ 0) (r : ℕ) (V : Variation (AffinePrincipal.obj p hp).M r), V.OpenOrbitBound

theorem exists_conjugate_bound (h : RationalPointTest) (p : PrimeChart.Pol d) :
    ∃ σ : ArithmeticAut, UniversalBound (MvPolynomial.map σ.toRingHom p) := by
  obtain ⟨σ,k,a,ha,he⟩ := exists_good_conjugate (insert 0 p.coeffs)
  have hc (i) : (MvPolynomial.map σ.toRingHom p).coeff i ∈ generated a := by
    rw [coeff_map]
    apply he
    by_cases hi : p.coeff i = 0
    · rw [hi]
      exact Finset.mem_insert_self ..
    exact Finset.mem_insert_of_mem (mem_coeffs_iff.mpr ⟨i,mem_support_iff.mpr hi,rfl⟩)
  exact ⟨σ,fun hp _ V => bound_of_generated hp hc ha h V⟩

/-- Invariance of a universal statement about a base. It does not
postulate conjugation of a specific Betti system or filtration. -/
def ConjugationInvariance : Prop :=
  ∀ (d : ℕ) (p : PrimeChart.Pol d) (σ : ArithmeticAut),
    UniversalBound (MvPolynomial.map σ.toRingHom p) → UniversalBound p

theorem universalBound_of_analytic (h : AnalyticZilberPink) (p : PrimeChart.Pol d) :
    UniversalBound p := by
  intro hp r V
  let B := AffinePrincipal.obj p hp
  have hZ := zilberPink_iff_moving_generic_bound.mpr (analyticZilberPink_iff_moving.mp h)
  exact Variation.openOrbitBound_of_numerical_nondense B.smooth
    (zilberPink_iff_numerical_nondensity.mp hZ B _ V)

/-- Neither conjunct has been established. -/
theorem analyticZilberPink_iff_rational_invariance :
    AnalyticZilberPink ↔ RationalPointTest ∧ ConjugationInvariance := by
  refine ⟨fun h => ⟨h.rationalWholeTest.pointTest,fun _ p _ _ => universalBound_of_analytic h p⟩,?_⟩
  rintro ⟨h,hi⟩
  apply analyticZilberPink_iff_single.mpr
  intro d p hp A V z hf hr hg hd hx hy
  obtain ⟨σ,he⟩ := exists_conjugate_bound h p
  exact hi _ p σ he hp _ V.V


end TubeModel
end
end ZilberPink.Coordinates
