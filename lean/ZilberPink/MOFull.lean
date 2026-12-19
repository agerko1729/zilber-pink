import ZilberPink.MOSmall
import ZilberPink.MIFull
import ZilberPink.TRConclusion

/-!
# Finiteness from weight-zero variations with full Lie algebra of monodromy

The infinitesimal actions of the two groups on the monodromy
summand have equal images. A realization theorem only needs to
address variations satisfying this equality.
-/

namespace ZilberPink.Coordinates

open Set

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {hs : M.Smooth} {z : X}

def Variation.FullMonodromyLie (V : Variation M r) (hs : M.Smooth) (z : X) : Prop :=
  lieSpace (V.rational_algebraicMonodromy z) = lieSpace (V.rational_genericGroup hs z)

namespace Variation.MonodromySplit

variable (D : V.MonodromySplit hs z)

theorem fullLie : D.moving.variation.FullMonodromyLie hs z :=
  D.moving.full_monodromy_of_commute D.monodromy D.actions_eq

theorem finite_of_representation (R : D.moving.weighted.RepresentedOnCover) (h : R.B.ArithmeticJointFinite R.W) :
    V.FiniteOptima :=
  D.finiteOptima_iff.mp (R.finiteOptima_plus hs h D.fixed.weighted D.zero)

theorem finite_of_samples (h : ∀ L : List X, L.length = D.fixed.variation.dimPointLie z →
    (D.moving.weighted.withFrozen L).V.FiniteOptima) : V.FiniteOptima :=
  D.finiteOptima_iff.mp (D.moving.weighted.finiteOptima_plus_of_period_zero D.fixed.weighted hs D.zero z le_rfl h)

end Variation.MonodromySplit

/-- A sufficient arithmetic hypothesis on one smooth base. -/
def ProjectiveModel.FullLieRealizations (M : ProjectiveModel X n) (hs : M.Smooth) : Prop :=
  ∀ (W : WeightedVariation M 0) (x : X), W.V.FullMonodromyLie hs x →
    4 ≤ W.r → 2 ≤ W.V.data.a (whole X) →
      ∃ R : W.RepresentedOnCover, R.B.ArithmeticJointFinite R.W

theorem Variation.finiteOptima_of_fullLieRealizations (V : Variation M r) (hs : M.Smooth)
    (h : M.FixedPart) (hr : M.FullLieRealizations hs) : V.FiniteOptima := by
  let x := Classical.arbitrary X
  obtain ⟨D⟩ := V.exists_monodromySplit hs x h
  by_cases ha : D.moving.variation.data.a (whole X) ≤ 1
  · exact V.finiteOptima_of_orbitSpread (D.spread ha)
  have hh : 4 ≤ D.s := by
    by_contra! hn
    exact ha (D.moving.variation.domain_le_one_low_rank (by omega) _)
  have hd : 2 ≤ D.moving.variation.data.a (whole X) := by omega
  obtain ⟨R, hf⟩ := hr D.moving.weighted x D.fullLie hh hd
  exact D.finite_of_representation R hf

end ZilberPink.Coordinates
