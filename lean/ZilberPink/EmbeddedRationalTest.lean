import ZilberPink.AffineArithmeticRealization
import ZilberPink.AffineMarkerRational
import ZilberPink.AffineMarkerSum
import ZilberPink.MTListSingle
import ZilberPink.WeightLiftExact

/-!
# A test for source optimality on rational bases with closed period embeddings
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open AffinePrincipal AffinePrincipal.Markers

/-- Test only the whole rational base, in weight one at the canonical level.
The filtration indices are unrestricted. -/
def EmbeddedRationalTest : Prop :=
  ∀ (d : ℕ) (q : RationalPolynomial d) (hq : q ≠ 0),
    let B := obj (rationalMap d q) (rationalMap_ne hq)
    ∀ (W : WeightedVariation B.M 1) (z : B.X),
      let Γ := W.V.monodromyGroup z ⊔ W.V.integralDomainGroup B.smooth z
      ∀ F : W.V.AlgebraicPeriodFactor B.smooth (Γ := Γ) (z := z) le_sup_left B.M,
        F.f = id → (optima W.V.data.e (inside univ)).Finite

theorem RationalWholeTest.embedded (h : RationalWholeTest) : EmbeddedRationalTest := by
  intro d q hq B W _ _ _ _
  exact h.finiteOptima B (stable _ (rationalMap_algebraic q) _) W.V _ isClosed_univ

theorem EmbeddedRationalTest.apply (h : EmbeddedRationalTest) {d : ℕ} {p : PrimeChart.Pol d} {hp : p ≠ 0}
    {q : RationalPolynomial d} (hq : q ≠ 0) (he : rationalMap d q = p)
    (W : WeightedVariation (obj p hp).M 1) (z : (obj p hp).X)
    (F : W.V.AlgebraicPeriodFactor (obj p hp).smooth
      (Γ := W.V.monodromyGroup z ⊔ W.V.integralDomainGroup (obj p hp).smooth z)
      (z := z) le_sup_left (obj p hp).M) (hf : F.f = id) :
    (optima W.V.data.e (inside univ)).Finite := by
  subst p
  exact h d q hq W z F hf
end
end ZilberPink.Coordinates
