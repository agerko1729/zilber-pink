import ZilberPink.RationalPowerFixed
import ZilberPink.RationalPowerPolynomial
import ZilberPink.RationalPowerAction
import ZilberPink.AffineArithmeticConclusion
import ZilberPink.LowDomainOptima

/-!
# An arithmetic test without fixed parts on rational affine bases
-/

namespace ZilberPink.Coordinates

open ModelObj AffinePrincipal Set
noncomputable section

theorem ModelObj.RegularIso.arithmeticOptimaFinite {A B : ModelObj} (F : RegularIso A B)
    (hA : A.M.StableOverAlgebraics) (hB : B.M.StableOverAlgebraics)
    (he : ∀ σ x, F.map (hA.act σ x) = hB.act σ (F.map x))
    {w : ℤ} {W : WeightedVariation A.M w}
    (h : (WeightedVariation.pullback F.inverse W).V.ArithmeticOptimaFinite) :
    W.V.ArithmeticOptimaFinite := by
  have hu := h.pullback F.regular B.smooth hA hB he
  have ht := WeightedVariation.pullback_eq_of_comp F.regular F.inverse A.M.regular_id W
    (funext F.map.symm_apply_apply)
  change (WeightedVariation.pullback F.regular (WeightedVariation.pullback F.inverse W)).V.ArithmeticOptimaFinite at hu
  rw [ht] at hu
  exact hu

/-- The inputs are closed sets defined over the algebraic numbers.
Competitors and optima can be arbitrary complex subvarieties. -/
def RationalMovingTest : Prop :=
  ∀ (d : ℕ) (q : RationalPolynomial d) (hq : q ≠ 0),
    let B := obj (rationalMap d q) (rationalMap_ne hq)
    ∀ (W : WeightedVariation B.M 0) (z : B.X), W.V.FullMonodromyLie B.smooth z →
      (∀ x, W.V.monodromyDimension x = W.r) → W.V.NoMonodromyInvariants z →
      4 ≤ W.r → 2 ≤ W.V.data.a (whole B.X) → 0 < d → 0 < W.V.data.p (whole B.X) →
      W.V.ArithmeticOptimaFinite

theorem RationalMovingTest.finite (h : RationalMovingTest) {d : ℕ} {q : RationalPolynomial d} (hq : q ≠ 0)
    {p : PrimeChart.Pol d} {hp : p ≠ 0} (he : rationalMap d q = p)
    (W : WeightedVariation (obj p hp).M 0) (z : (obj p hp).X)
    (hFull : W.V.FullMonodromyLie (obj p hp).smooth z) (hRank : ∀ x, W.V.monodromyDimension x = W.r)
    (hn : W.V.NoMonodromyInvariants z) : W.V.ArithmeticOptimaFinite := by
  subst p
  let B := obj (rationalMap d q) hp
  have hb := stable (rationalMap d q) (rationalMap_algebraic q) hp
  by_cases ha : 2 ≤ W.V.data.a (whole B.X)
  swap
  · have ht : W.V.data.a (whole B.X) ≤ 1 := by omega
    exact fun _ hA => (W.V.finite_defined_of_domain_le_one hb ht hA).1
  have hr : 4 ≤ W.r := by
    by_contra! hh
    have hu := W.V.domain_le_one_low_rank (by omega) (whole B.X)
    omega
  have ht : 0 < W.V.data.p (whole B.X) := hn.period_pos B.smooth (by omega)
  have hk : W.V.data.p (whole B.X) ≤ (d : ℤ) :=
    (W.V.period_le_sdim _).trans_eq (dimension _ _)
  exact h d q hq W z hFull hRank hn hr ha (by omega) ht

end
end ZilberPink.Coordinates
