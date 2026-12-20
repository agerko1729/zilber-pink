import ZilberPink.ArithmeticFiniteness
import ZilberPink.FiniteUnion
import ZilberPink.CompactFullDomain

/-!
# The finite-union conjecture for the atypical Hodge locus

This is the coordinate version of Baldi, Klingler and Ullmo,
Definition 2.2 and Conjecture 2.5 (arXiv:2107.08838), with
the singularity test on the classical closure in the chosen
domain quotient. Later modules identify this test on the
reduced period closure and compare it with a supplied
algebraic period image. The universal finiteness statement
and general existence of such models remain open in Lean.
-/

namespace ZilberPink.Coordinates

/-- One level is fixed for both the dimension and singularity
tests. There is no positive-period-dimension restriction. -/
def AtypicalLocusConjecture : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [IrreducibleSpace X] (n : ℕ)
    (M : ProjectiveModel X n) (hs : M.Smooth)
    (r : ℕ) (V : Variation M r) (z : X) (Γ : Subgroup (RationalChange r))
    (hΓ : V.monodromyGroup z ≤ Γ), V.ArithmeticLevel hs z Γ →
      FiniteUnion (V.chosenCombined hΓ (V.hodgeSingular hΓ))

/-- The stronger conclusion also gives numerical finiteness
separately and properness of both unions. -/
theorem ArithmeticFiniteness.atypicalLocus (h : ArithmeticFiniteness) : AtypicalLocusConjecture :=
  fun X _ _ n M hs r V z Γ hΓ hl => (h X n M hs r V z Γ hΓ hl).2.1.finiteUnion

namespace Variation

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n r : ℕ} {M : ProjectiveModel X n} (V : Variation M r) (hs : M.Smooth)
    {z : X} {Γ : Subgroup (RationalChange r)} (hΓ : V.monodromyGroup z ≤ Γ)
    (hl : V.ArithmeticLevel hs z Γ)

include hs hl

theorem finiteUnion_small (h : r ≤ 3 ∨ V.data.p (whole X) = 0 ∨ V.data.a (whole X) ≤ 1) :
    FiniteUnion (V.chosenCombined hΓ (V.hodgeSingular hΓ)) :=
  (V.domainConclusion_of_small hs hΓ hl.domain h).2.2.2.1.finiteUnion

theorem finiteUnion_compact_full (h : M.ClassicallyCompact) (hp : V.data.p (whole X) = V.data.a (whole X)) :
    FiniteUnion (V.chosenCombined hΓ (V.hodgeSingular hΓ)) :=
  (V.domainConclusion_compact_full hs hΓ hl.domain h hp).2.2.2.1.finiteUnion

end Variation
end ZilberPink.Coordinates
