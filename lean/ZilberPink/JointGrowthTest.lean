import ZilberPink.JointGrowthBound
import ZilberPink.PointExcessConclusion

/-!
# Zilber–Pink as a bound on the growth of joint Hodge orbit ranks
-/

namespace ZilberPink.Coordinates.JointGrowth

open Set AffinePrincipal AffinePrincipal.Incidence
noncomputable section
variable {f : ℕ → ℕ}

def ComplexGrowth (f : ℕ → ℕ) : Prop :=
  ∀ (d : ℕ) (p : PrimeChart.Pol d) (hp : p ≠ 0), let B := obj p hp
    ∀ W : WeightedVariation B.M 0, PointExcess.HasMonodromyRanks W → 4 ≤ W.r → 0 < d →
    W.V.data.p (whole B.X) = d → ∀ S : Set B.X, Dense S →
      W.V.data.a (whole B.X) ≤ slope W S + d + f (d + W.r)

theorem analyticZilberPink_iff (hf : PointExcess.SmallOnRays f) : AnalyticZilberPink ↔ ComplexGrowth f := by
  constructor
  · intro h d p hp B W ⟨z,hF,_⟩ _ _ _ S hs
    have hZ := zilberPink_iff_moving_generic_bound.mpr (analyticZilberPink_iff_moving.mp h)
    have hv := zilberPink_iff_numerical_nondensity.mp hZ
    have hh : Bound W (whole B.X) False (f (d + W.r)) :=
      bound_of_finite W _ (Int.natCast_nonneg _) (fun L => hv.finiteOptima B (adjoin W L).V)
    have hk := hh S (subset_univ S) (fun x _ => hs x) False.elim
    rw [show (whole B.X : Set B.X) = univ from rfl,slope_eq_of_full W hF,dimension] at hk
    omega
  intro h
  apply (PointExcess.analyticZilberPink_iff hf).mpr
  intro d p hp B W hm hr hd he
  apply not_dense_of_bound
  intro S _ hs _
  have hk := h d p hp W hm hr hd he S (fun x => hs (mem_univ x))
  change W.V.data.a (whole B.X) ≤ slope W S + d + f (d + W.r) at hk
  obtain ⟨z,hF,_⟩ := hm
  rw [show (whole B.X : Set B.X) = univ from rfl,slope_eq_of_full W hF,dimension,Int.toNat_natCast]
  omega

def RationalGrowth (arith : Prop) (f : ℕ → ℕ) : Prop :=
  ∀ (d : ℕ) (q : RatPol d) (hq : q ≠ 0), let B := openObj q hq
    ∀ W : WeightedVariation B.M 0, PointExcess.HasMonodromyRanks W → 4 ≤ W.r → 0 < d →
    ∀ Y, PointExcess.Input arith W.V Y → Bound W Y arith (f (d + W.r))

theorem RationalGrowth.test {arith : Prop} (h : RationalGrowth arith f) : PointExcess.Test arith f := by
  intro d q hq B W z hF hR hI hr _ hd _ Y hy
  unfold PointExcess.threshold
  rw [dimension,Int.toNat_natCast]
  exact not_dense_of_bound W Y (h d q hq W ⟨z,hF,hR,hI⟩ hr hd Y hy)

theorem rationalPointTest_iff (hf : PointExcess.SmallOnRays f) :
    RationalPointTest ↔ RationalGrowth False f := by
  refine ⟨?_,fun h => (PointExcess.rationalPointTest_iff hf).mpr h.test⟩
  intro h _ q hq B W _ _ _ Y _
  exact bound_of_finite W Y (Int.natCast_nonneg _) (fun L => h.finiteOptima q hq (adjoin W L).V)

theorem arithmeticTest_iff (hf : PointExcess.SmallOnRays f) :
    RationalSweep.ArithmeticTest ↔ RationalGrowth True f := by
  refine ⟨?_,fun h => (PointExcess.arithmeticTest_iff hf).mpr h.test⟩
  intro h _ q hq B W _ _ _ Y hy
  have he : Y = whole B.X := hy.2.2 trivial
  subst Y
  exact bound_of_arithmetic W _ (CMSweep.stable_open q hq) h B.M.definedOverAlgebraics_univ (Int.natCast_nonneg _)

end
end ZilberPink.Coordinates.JointGrowth
