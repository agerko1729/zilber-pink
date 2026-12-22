import ZilberPink.BKUCases
import ZilberPink.CommonPole.Fixed

/-!
# Proper period maps with polynomial modular invariants

This uses the actual period image and includes its singularity clause.
The comparison hypothesis is automatic for the indicated sum of elliptic
systems. It permits other variations with the same pointwise orbit dimensions.
-/

namespace ZilberPink.Legendre.ModularValuation.ArithmeticSlices

open Coordinates Factors DomainQuotient WeightedVariation
noncomputable section

/-- The slice criterion gives finiteness on the actual period image. -/
theorem proper {B : ModelObj} {r k : ℕ} {f : Fin k → Polynomial ℂ}
    (h : ArithmeticSlices f) (D : StalkVariation B.M r)
    (z : B.X) (Γ : Subgroup (RationalChange r)) (hg : D.atlas.monodromyGroup z ≤ Γ)
    (hl : D.atlas.ArithmeticLevel B.smooth z Γ) (hp : IsProperMap (D.atlas.hodgePeriodMap hg B.smooth))
    (U : Fin k → UpperCharts B.M)
    (hr : ∀ x, D.atlas.pointOrbitRank x = (classes (fun i => (U i).value x x)).ncard)
    (hc : ∀ x, ∃ t : ℂ, ∀ i, (U i).jValue x = (f i).eval t) :
    (maximalMembers (BKU.atypical D.atlas hg)).Finite ∧ ZilberPink.locus (BKU.atypical D.atlas hg) ≠ Set.univ := by
  obtain ⟨hu,he⟩ := BKU.of_finiteOptima B D z Γ hg hl hp (D.atlas.pullbackZilberPink_iff.mp (h.modular U hr hc))
  exact ⟨hu.1,he⟩

theorem projectors {B : ModelObj} {k : ℕ} {w : ℤ} {f : Fin k → Polynomial ℂ}
    (h : ArithmeticSlices f) (L : List (WeightedVariation B.M w)) (U : Fin k → UpperCharts B.M)
    (hr : ∀ x, (sum L).V.pointOrbitRank x = (classes (fun i => (U i).value x x)).ncard)
    (hc : ∀ x, ∃ t : ℂ, ∀ i, (U i).jValue x = (f i).eval t) (Y : Subvariety B.X) :
    PairProjector.Bound (B:=B) L Y (PointExcess.drops False (sum L).V Y 1) :=
  PairProjector.of_finite ((sum L).V.pullbackZilberPink_iff.mp (h.modular U hr hc)) Y

end
end ZilberPink.Legendre.ModularValuation.ArithmeticSlices

namespace ZilberPink.Coordinates.BKU

open Legendre Factors IncidenceCount DomainQuotient
noncomputable section

/-- An unconditional instance of the maximal-member conclusion in
`Conjecture`. The level can be any admissible arithmetic level. -/
theorem polynomial_modular (B : ModelObj) {r k d : ℕ} (D : StalkVariation B.M r)
    (z : B.X) (Γ : Subgroup (RationalChange r)) (hg : D.atlas.monodromyGroup z ≤ Γ)
    (hl : D.atlas.ArithmeticLevel B.smooth z Γ)
    (hp : IsProperMap (D.atlas.hodgePeriodMap hg B.smooth))
    (U : Fin k → UpperCharts B.M)
    (hr : ∀ x, D.atlas.pointOrbitRank x = (classes (fun i => (U i).value x x)).ncard)
    {l : ℚ} (hd : 0 < d) (hn : l ≠ 0) (f : Fin k → Polynomial ℂ)
    (b : Fin k → ℂ) (hb : rationalDifferences b)
    (hf : ∀ i, f i ∈ (fun p => Polynomial.taylor (b i) p) '' weightedCoordinates d l ∪ Set.range Polynomial.C)
    (hc : ∀ x, ∃ t : ℂ, ∀ i, (U i).jValue x = (f i).eval t) :
    (maximalMembers (atypical D.atlas hg)).Finite ∧ ZilberPink.locus (atypical D.atlas hg) ≠ Set.univ :=
  (ModularValuation.FixedSlots.translated hd hn hb hf).proper D z Γ hg hl hp U hr hc

end
end ZilberPink.Coordinates.BKU

namespace ZilberPink.Coordinates.PairProjector

open Legendre Factors IncidenceCount WeightedVariation

/-- The point-independent denominator estimate on *any* irreducible
input of the base, for any list with the indicated orbit dimensions. -/
theorem polynomial_modular {B : ModelObj} {k d : ℕ} {w : ℤ} (L : List (WeightedVariation B.M w))
    (U : Fin k → UpperCharts B.M)
    (hr : ∀ x, (sum L).V.pointOrbitRank x = (classes (fun i => (U i).value x x)).ncard)
    {l : ℚ} (hd : 0 < d) (hn : l ≠ 0) (f : Fin k → Polynomial ℂ)
    (b : Fin k → ℂ) (hb : rationalDifferences b)
    (hf : ∀ i, f i ∈ (fun p => Polynomial.taylor (b i) p) '' weightedCoordinates d l ∪ Set.range Polynomial.C)
    (hc : ∀ x, ∃ t : ℂ, ∀ i, (U i).jValue x = (f i).eval t)
    (Y : Subvariety B.X) :
    Bound (B:=B) L Y (PointExcess.drops False (sum L).V Y 1) :=
  (ModularValuation.FixedSlots.translated hd hn hb hf).projectors L U hr hc Y

end ZilberPink.Coordinates.PairProjector
