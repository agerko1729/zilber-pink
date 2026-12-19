import ZilberPink.BBTLegendrePeriod
import ZilberPink.BBTLegendreCharts
import ZilberPink.BBTLegendreFull
import ZilberPink.BBTSpaces
import ZilberPink.LegendrePair

/-!
# Algebraic period factorization for the Legendre family

At full modular level the quotient is the whole affine j-line.
The local extension equations hold at every value of j.
-/

namespace ZilberPink.Legendre

open Coordinates AffineLine Set Function
noncomputable section

namespace Parameter

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}
  (A : Parameter M) (hs : M.Smooth) (ha : A.variation.data.a (whole X) = 1) (z : X)

/-- A regular j-function gives the factor at the full modular level. -/
def jFactor {f : X → Space ∅} (hf : M.RegularInCharts JTarget f)
    (he : ∀ x, coord (f x) = jInvariant (A.f x)) :
    A.variation.AlgebraicPeriodFactor hs (A.charts.monodromy_le_level z) JTarget := by
  have hD := A.charts.hodgeDomain_eq_univ hs ha z
  let E := Modular.embed hD
  refine ⟨f,hf,E,E.isClosedEmbedding,?_,?_⟩
  · intro x
    apply Modular.injective_invariant
    exact (Modular.invariant_embed hD _).trans ((he x).trans (A.period_jInvariant hs z x).symm)
  intro t
  have hl := A.charts.arithmetic_level hs ha z
  obtain ⟨k,⟨L⟩⟩ := A.variation.exists_domainEmbeddingChart hs (A.charts.monodromy_le_level z) hl.domain
    (E (JTarget.point t))
  obtain ⟨g,b,hg,hb,h⟩ := Modular.analytic_extensions hD t L
  exact ⟨0,k,L,g,b,one_ne_zero,hg,hb,h⟩

end Parameter

theorem usual_arithmetic_level (z : Space twice) :
    usual.variation.ArithmeticLevel (smooth twice) z Modular.level :=
  usual.charts.arithmetic_level (smooth twice) usual_domain z

def usualFactor (z : Space twice) :
    usual.variation.AlgebraicPeriodFactor (smooth twice) (usual.charts.monodromy_le_level z) JTarget :=
  usual.jFactor (smooth twice) usual_domain z regular_jMap (by simp [jMap,usual,shifted])

@[simp] theorem usualFactor_f (z : Space twice) : (usualFactor z).f = jMap := rfl

theorem surjective_usualFactor (z : Space twice) : Surjective (usualFactor z).f := surjective_jMap

theorem usualFactor_empty (z : Space twice) :
    usual.variation.algebraicAtypical (usualFactor z).regular = ∅ :=
  (usualFactor z).algebraicAtypical_empty_of_smooth_full (usual_arithmetic_level z).domain
    (smooth ∅) ((sdim_whole ∅).trans usual_domain.symm)

theorem usualFactor_finite (z : Space twice) :
    FiniteUnion (usual.variation.algebraicAtypical (usualFactor z).regular) := by
  rw [← (usualFactor z).atypical_eq (usual_arithmetic_level z).domain (surjective_usualFactor z).denseRange,
    usual.variation.atypicalBySheaf_eq]
  exact usual_zilberPink z Modular.level (usual.charts.monodromy_le_level z) (usual_arithmetic_level z)

open CategoryTheory in
/-- The isomorphism includes the sheaves of reduced holomorphic germs. -/
def usualPeriodIso (z : Space twice) (Y : Subvariety (Space twice)) :
    (JTarget.partFunctions (regular_jMap.imageClosure Y : Set (Space ∅))).space ≅
      usual.variation.periodSpace (smooth twice) (usual.charts.monodromy_le_level z)
        (usual_arithmetic_level z).domain Y :=
  (usualFactor z).spaceIso (usual_arithmetic_level z).domain Y

end
end ZilberPink.Legendre
