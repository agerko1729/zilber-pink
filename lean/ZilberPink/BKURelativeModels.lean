import ZilberPink.BKUBandRoute

/-!
# Precisely which arithmeticity is extra in the comparison route
-/

namespace ZilberPink.Coordinates.BKU

open Function Set Filter
open scoped Topology
noncomputable section

open DomainQuotient

open AffinePrincipal

/-- The systems realizing the loop matrices need arithmetic charts
and arithmeticity of their optima on the input. No finiteness
hypothesis or size bound enters this definition. -/
def RelativeRealizations : Prop :=
  ∀ (d : ℕ) (q : RationalPolynomial d) (hq : q ≠ 0),
    let B := obj (rationalMap d q) (rationalMap_ne hq)
    ∀ (r : ℕ) (V : Variation B.M r), V ∈ B.movingRepresentatives r →
      ∀ Y : Subvariety B.X, Chow.DefinedOverAlgebraics B.M.chow (Y : Set B.X) → 0 < V.data.p Y →
        (∃ x ∈ (Y : Set B.X), 2 ≤ V.data.a Y - V.pointOrbitRank x) →
        ∃ (W : WeightedVariation B.M 0) (z : B.X) (F : Mat W.r →ₗ[ℂ] Mat r),
          V.FullMonodromyLie B.smooth z ∧ W.V.LoopMap V z F ∧
          W.V.HasArithmeticCharts (Y : Set B.X) ∧
          ∀ Z ∈ optima W.V.data.e (inside (Y : Set B.X)), Chow.DefinedOverAlgebraics B.M.chow (Z : Set B.X)

/-- General existence and descent are additional obligations
even when finiteness is available. -/
theorem relativeComparisons_iff : RelativeComparisons ↔ RelativeRealizations ∧ RationalPointTest := by
  constructor
  · intro h
    refine ⟨?_,h.rational⟩
    intro d q hq B r V hV Y hY hp hd
    obtain ⟨W,z,F,hz,hF,u,hu⟩ := h d q hq r V hV Y hY hp hd
    have hγ := (exists_controlledPaths W.V u).choose_spec
    obtain ⟨hc,_,he⟩ := (hγ.optimumTest_iff (rationalMap_algebraic q) W.weight hY).mp hu
    exact ⟨W,z,F,hz,hF,hc,he⟩
  · rintro ⟨h,hr⟩ d q hq B r V hV Y hY hp hd
    obtain ⟨W,z,F,hz,hF,hc,he⟩ := h d q hq r V hV Y hY hp hd
    have ha := rationalMap_algebraic q
    have hb : B.M.StableOverAlgebraics := stable _ ha _
    have hf := hr.whole.finiteOptima B hb W.V _ Y.isClosed
    have hγ := (exists_controlledPaths W.V z).choose_spec
    exact ⟨W,z,F,hz,hF,z,(hγ.optimumTest_iff ha W.weight hY).mpr ⟨hc,hf,he⟩⟩

theorem relativeComparisons_iff_conjecture (h : TubeModel.IntegralConjugateTraces) :
    RelativeComparisons ↔ RelativeRealizations ∧ Conjecture := by
  rw [relativeComparisons_iff,conjecture_iff_analytic,
    TubeModel.analyticZilberPink_iff_rational_of_integral_traces h]


end
end ZilberPink.Coordinates.BKU
