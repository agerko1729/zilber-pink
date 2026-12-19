import ZilberPink.FFPullback
import ZilberPink.BFTransfer

/-!
# Arithmetic hypotheses for eliminating a constant summand

For a single moving map, complex finiteness on one external
power suffices. Arithmetic finiteness on the simultaneous
family powers of that model is one way to obtain it. The
broader arithmetic assumption on arbitrary closed inputs of
all external powers also allows a list of moving maps.

All arithmetic assumptions concern the ambient system. The
frozen fibers, the constant summand and the input on the
source may be defined only over the complex numbers.
-/

namespace ZilberPink.Coordinates.ModelObj

open WeightedVariation

variable (S B : ModelObj) {w : ℤ} (W : WeightedVariation B.M w)
    (V C : WeightedVariation S.M w) {g : S.X → B.X} (hg : S.M.RegularInCharts B.M g)

theorem finiteOptima_plus_of_external
    (hq : (W.V.pullback hg).LocalHodgeQuotient V.V) (hp : C.V.data.p (whole S.X) = 0)
    (z : S.X) {k : ℕ} (hk : C.V.dimPointLie z ≤ k)
    (h : (S.ambient.joint B W (k + 1)).V.FiniteOptima) : (V.plus C).V.FiniteOptima := by
  apply finiteOptima_plus_of_maps hg W V C S.smooth hq hp z hk
  intro f hf
  obtain ⟨he, hl⟩ := S.embedding_ambient_powerMap B hf
  rw [← S.pullback_joint_powerMap S.ambient B W S.regular_intoAmbient hf]
  exact h.embedding (S.regular_powerMap S.ambient B S.regular_intoAmbient hf) he hl

theorem finiteOptima_plus_of_arithmetic_power (hB : B.M.StableOverAlgebraics)
    (hq : (W.V.pullback hg).LocalHodgeQuotient V.V) (hp : C.V.data.p (whole S.X) = 0)
    (z : S.X) {k : ℕ} (hk : C.V.dimPointLie z ≤ k)
    (h : (S.ambient.power B (k + 1)).ArithmeticPowerFinite (S.ambient.joint B W (k + 1))) :
    (V.plus C).V.FiniteOptima :=
  S.finiteOptima_plus_of_external B W V C hg hq hp z hk
    ((S.ambient.power B (k + 1)).finiteOptima_of_arithmetic_powers _
      (S.ambient.power_stable B S.ambient_stable hB (k + 1)) h)

theorem finiteOptima_plus_of_arithmetic_joint (hB : B.M.StableOverAlgebraics)
    (hq : (W.V.pullback hg).LocalHodgeQuotient V.V) (hp : C.V.data.p (whole S.X) = 0)
    (h : B.ArithmeticJointFinite W) : (V.plus C).V.FiniteOptima :=
  S.finiteOptima_plus_of_external B W V C hg hq hp (Classical.arbitrary S.X) le_rfl
    (h.joint hB S.ambient_stable _)

/-- A joint moving system can itself be a local quotient of
several regular pullbacks. Freezing it freezes all its slots
at once. -/
theorem finiteOptima_plus_of_pullbacks (L : List (WeightedVariation S.M w))
    (hL : ∀ U ∈ L, ∃ (f : S.X → B.X) (hf : S.M.RegularInCharts B.M f), pullback hf W = U)
    (hq : (sum L).V.LocalHodgeQuotient V.V) (hp : C.V.data.p (whole S.X) = 0)
    (hB : B.M.StableOverAlgebraics) (h : B.ArithmeticJointFinite W) : (V.plus C).V.FiniteOptima := by
  let P := fun U : WeightedVariation S.M w =>
    ∃ (f : S.X → B.X) (hf : S.M.RegularInCharts B.M f), pullback hf W = U
  have hf (Y : List S.X) : ∃ K, sum K = (sum L).frozenList Y ∧ ∀ U ∈ K, P U := by
    induction Y with
    | nil => exact ⟨[], rfl, by simp⟩
    | cons y Y ih =>
      obtain ⟨K, he, hK⟩ := ih
      let T := L.map fun U => U.freeze y
      have ht : sum T = (sum L).freeze y := (pullback_sum (S.M.regular_const S.M y) L).symm
      refine ⟨T ++ K, by rw [sum_append, ht, he, frozenList_cons], fun U hU => ?_⟩
      rcases List.mem_append.mp hU with hT | hU
      · obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hT
        obtain ⟨f, hf, rfl⟩ := hL A hA
        exact ⟨_, S.M.regular_const B.M (f y), rfl⟩
      · exact hK U hU
  apply V.finiteOptima_plus_of_period_zero C S.smooth hp (Classical.arbitrary S.X) le_rfl
  intro Y _
  obtain ⟨K, he, hK⟩ := hf Y
  have hLK : ∀ U ∈ L ++ K, P U := fun U hU => (List.mem_append.mp hU).elim (hL U) (hK U)
  have hu := S.finiteOptima_of_pullbacks B W (L ++ K) hLK hB h
  rw [sum_append, he] at hu
  exact hu.quotient S.smooth (quotient_withFrozen hq Y)

end ZilberPink.Coordinates.ModelObj
