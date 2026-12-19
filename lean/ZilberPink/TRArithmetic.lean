import ZilberPink.TRFrozen
import ZilberPink.TRProjection
import ZilberPink.FFArithmetic

/-!
# Eliminating constant summands after rational representations

Arithmetic hypotheses are imposed only on powers of the
ambient system. The represented moving system and the
period-zero summand share a weight, which can differ from
the weight of the ambient system.
-/

namespace ZilberPink.Coordinates

namespace WeightedVariation

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {w w' : ℤ} (U : WeightedVariation M w) (V C : WeightedVariation M w')

theorem frozenList_period_zero (L : List X) (Z : Subvariety X) : (U.frozenList L).V.data.p Z = 0 := by
  have he (i x y : X) : (U.frozenList L).V.H i x = (U.frozenList L).V.H i y := by
    induction L with
    | nil => rfl
    | cons z L ih => exact congrArg (HodgeSum.block (U.V.H z z)) ih
  change (maxRank _ ((U.frozenList L).V.periodTest (Z : Set X)) : ℤ) = 0
  rw [period_zero_of_fixed_flags _ _ (fun i x _ y _ _ _ p => by rw [he i x y]), Nat.cast_zero]

theorem finiteOptima_plus_of_representation (hs : M.Smooth) (hq : U.V.LocalHodgeRepresentation V.V)
    (hp : C.V.data.p (whole X) = 0) (z : X) {k : ℕ} (hk : C.V.dimPointLie z ≤ k)
    (h : ∀ L : List X, L.length = k → (U.withFrozen L).V.FiniteOptima) : (V.plus C).V.FiniteOptima :=
  V.finiteOptima_plus_of_period_zero C hs hp z hk
    (fun L hL => (representation_withFrozen hq L).finiteOptima hs (h L hL))

end WeightedVariation

namespace ModelObj

open WeightedVariation

variable (S B : ModelObj) {w w' : ℤ} (W : WeightedVariation B.M w) (V C : WeightedVariation S.M w')
    {g : S.X → B.X} (hg : S.M.RegularInCharts B.M g)

theorem finiteOptima_plus_of_representation_external
    (hq : (W.V.pullback hg).LocalHodgeRepresentation V.V) (hp : C.V.data.p (whole S.X) = 0)
    (z : S.X) {k : ℕ} (hk : C.V.dimPointLie z ≤ k)
    (h : (S.ambient.joint B W (k + 1)).V.FiniteOptima) : (V.plus C).V.FiniteOptima := by
  apply (pullback hg W).finiteOptima_plus_of_representation V C S.smooth hq hp z hk
  intro L hL
  subst k
  have hf := frozenMaps_regular hg L
  obtain ⟨he, hl⟩ := S.embedding_ambient_powerMap B hf
  rw [← sum_pullback_frozenMaps hg W L, ← S.pullback_joint_powerMap S.ambient B W S.regular_intoAmbient hf]
  exact h.embedding (S.regular_powerMap S.ambient B S.regular_intoAmbient hf) he hl

theorem finiteOptima_plus_of_representation_power (hB : B.M.StableOverAlgebraics)
    (hq : (W.V.pullback hg).LocalHodgeRepresentation V.V) (hp : C.V.data.p (whole S.X) = 0)
    (z : S.X) {k : ℕ} (hk : C.V.dimPointLie z ≤ k)
    (h : (S.ambient.power B (k + 1)).ArithmeticPowerFinite (S.ambient.joint B W (k + 1))) :
    (V.plus C).V.FiniteOptima :=
  S.finiteOptima_plus_of_representation_external B W V C hg hq hp z hk
    ((S.ambient.power B (k + 1)).finiteOptima_of_arithmetic_powers _
      (S.ambient.power_stable B S.ambient_stable hB (k + 1)) h)

theorem finiteOptima_plus_of_representation_joint (hB : B.M.StableOverAlgebraics)
    (hq : (W.V.pullback hg).LocalHodgeRepresentation V.V) (hp : C.V.data.p (whole S.X) = 0)
    (h : B.ArithmeticJointFinite W) : (V.plus C).V.FiniteOptima :=
  S.finiteOptima_plus_of_representation_external B W V C hg hq hp (Classical.arbitrary S.X) le_rfl
    (h.joint hB S.ambient_stable _)

theorem finiteOptima_plus_of_representation_pullbacks (L : List (WeightedVariation S.M w))
    (hL : ∀ U ∈ L, ∃ (f : S.X → B.X) (hf : S.M.RegularInCharts B.M f), pullback hf W = U)
    (hq : (sum L).V.LocalHodgeRepresentation V.V) (hp : C.V.data.p (whole S.X) = 0)
    (hB : B.M.StableOverAlgebraics) (h : B.ArithmeticJointFinite W) : (V.plus C).V.FiniteOptima := by
  apply (sum L).finiteOptima_plus_of_representation V C S.smooth hq hp (Classical.arbitrary S.X) le_rfl
  intro Y _
  exact S.finiteOptima_plus_of_pullbacks B W (sum L) ((sum L).frozenList Y) L hL
    (Variation.LocalHodgeQuotient.refl _) ((sum L).frozenList_period_zero Y _) hB h

end ModelObj
end ZilberPink.Coordinates
