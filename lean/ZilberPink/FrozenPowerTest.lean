import ZilberPink.FrozenPowerPeriod
import ZilberPink.FrozenPowerJoin

/-! The same short power controls every period-zero summand and every monodromy splitting. -/

namespace ZilberPink.Coordinates.ShortPower

open Set Function ModelObj WeightedVariation
noncomputable section

variable {A B : ModelObj} {w : ℤ} {d : ℕ}


variable {V : WeightedVariation A.M w} {W : WeightedVariation B.M w}

theorem Matches.frozenPair (h : Matches V W) (x : A.X) : Matches (FrozenOne.pair V x) W :=
  (h.pullback (A.M.regular_const A.M x)).plus h

theorem Test.finite_frozenPair (h : Test d W) (hp : V.V.data.p (whole A.X) ≤ d)
    (hm : Matches V W) (x : A.X) : (V.V.frozenPair x).FiniteOptima :=
  h.finite (A:=A) (V:=FrozenOne.pair V x) ((congrFun (period_frozenPair V x) _).trans_le hp) (hm.frozenPair x)

theorem Test.finite_fixed (h : Test d W) (hp : V.V.data.p (whole A.X) ≤ d)
    (hm : Matches V W) (C : WeightedVariation A.M w) (hc : C.V.data.p (whole A.X) = 0) :
    (V.plus C).V.FiniteOptima :=
  FrozenOne.finiteOptima V C hc (h.finite_frozenPair hp hm)

theorem Test.finite_moving {r : ℕ} {U : Variation A.M r} {z : A.X} {T : WeightedVariation B.M 0}
    (h : Test d T) (D : U.MonodromySplit A.smooth z) (hp : U.data.p (whole A.X) ≤ d)
    (hm : Matches D.moving.weighted T) : U.FiniteOptima :=
  FrozenOne.moving_finiteOptima (⟨r,U,rfl⟩ : WeightedVariation A.M U.weight) D
    (h.finite_frozenPair (A:=A) (V:=D.moving.weighted) ((congrFun D.moving_period _).trans_le hp) hm)

theorem test_iff_fixed (d : ℕ) (W : WeightedVariation B.M w) : Test d W ↔
    ∀ (A : ModelObj) (V C : WeightedVariation A.M w),
      (V.plus C).V.data.p (whole A.X) ≤ d → C.V.data.p (whole A.X) = 0 → Matches V W → (V.plus C).V.FiniteOptima := by
  constructor
  · intro h A V C hp hc hm
    rw [period_plus_fixed V C hc] at hp
    exact h.finite_fixed hp hm C hc
  intro h
  apply (test_iff d W).mpr
  intro A V hp hm
  have he := h A V (empty A.M w)
  rw [plus_empty] at he
  exact he hp rfl hm

end
end ZilberPink.Coordinates.ShortPower
