import ZilberPink.IntegralCentersMarked
import ZilberPink.IntegralCentersLocal
import ZilberPink.MarkedGermArithmetic

/-!
# A locally algebraic marking germ fills the arithmetic relation locus under the pole test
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

open PathCover Fuchsian Fuchsian.Infinitesimal Equations.Filtered

/-- Equations may have arbitrary complex coefficients and describe
only the germ relative to the arithmetic relations among the poles. -/
def PolynomialMarks (u : Vec k) : Prop :=
  ∀ (P : Finset ℂ), Finset.univ.image u = P →
    ∀ (r : ℕ) (V : Variation (AffineLine.model P) r) (x : punctured P), IsAlgebraic ℚ x.val →
      V.weight = 0 → V.FullMonodromyLie (AffineLine.smooth P) (ClosedFamily.mark x) →
      ∃ (R : Set (Path x x)) (Q : Set (PrimeChart.Pol k)), R.Finite ∧ Generates R ∧
        ∀ᶠ v in 𝓝 u, Specialization.Specializes u v →
          (Carries V x R (Finset.univ.image v) ↔ ∀ p ∈ Q, MvPolynomial.eval v p = 0)

theorem LocalMarks.polynomial {u : Vec k} (h : LocalMarks u) : PolynomialMarks u := by
  intro P hp r V x hx hw hv
  obtain ⟨R,hr,hg,he⟩ := h P hp r V x hx hw hv
  exact ⟨R,∅,hr,hg,he.mono (fun v h hs => ⟨fun _ _ he => he.elim,fun _ => h hs⟩)⟩

/-- The arithmetic points on the marked locus force any local
complex polynomial consequence on the entire relation locus. -/
theorem marked_polynomial (hi : AlgebraicIsolatedPoles) {u : Vec k} (hp : Finset.univ.image u = P)
    {r : ℕ} (V : Variation (AffineLine.model P) r) {x : punctured P} (hx : IsAlgebraic ℚ x.val)
    {R : Set (Path x x)} (hr : R.Finite) (hg : Generates R) {p : PrimeChart.Pol k}
    (h : ∀ᶠ v in 𝓝 u, Specialization.Specializes u v → (∀ i, IsAlgebraic ℚ (v i)) →
      Carries V x R (Finset.univ.image v) → MvPolynomial.eval v p = 0) :
    ∀ v, Specialization.Specializes u v → MvPolynomial.eval v p = 0 := by
  intro v hv
  apply specializes_zero_of_algebraic_approach p _ hv
  have he := marked_isolated (s:=id) V hx hr hg isOpen_univ (mem_univ u) hp
  apply (he.and_eventually h).mono
  rintro y ⟨⟨hy,hp⟩,hh⟩
  have ha (i) : IsAlgebraic ℚ (y i) := hi _ hp _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  exact ⟨ha,hh (mem_parameterClosure.mp hy.2.1) ha hy.2.2⟩

theorem polynomialMarks_iff (hi : AlgebraicIsolatedPoles) (u : Vec k) : PolynomialMarks u ↔ LocalMarks u := by
  refine ⟨?_,LocalMarks.polynomial⟩
  intro h P hp r V x hx hw hv
  obtain ⟨R,Q,hr,hg,he⟩ := h P hp r V x hx hw hv
  refine ⟨R,hr,hg,he.mono fun v h hs => (h hs).mpr fun p hp' => ?_⟩
  exact marked_polynomial hi hp V hx hr hg (he.mono fun _ h hs _ hc => (h hs).mp hc p hp') v hs


end TubeModel
end
end ZilberPink.Coordinates
