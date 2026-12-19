import ZilberPink.RationalPowerReduction
import ZilberPink.OrbitSpread
import ZilberPink.SingularFlat
import ZilberPink.ArithmeticDensity

/-!
# Arithmetic tests on individual irreducible inputs
-/

namespace ZilberPink.Coordinates

open ModelObj AffinePrincipal Set
noncomputable section

/-- The only inputs to be tested are those with an orbit drop of at least
two at some point. The input itself may be singular. -/
def Variation.ArithmeticDropTest {B : ModelObj} {r : ℕ} (V : Variation B.M r) : Prop :=
  ∀ Y : Subvariety B.X, Chow.DefinedOverAlgebraics B.M.chow (Y : Set B.X) →
    0 < V.data.p Y → (∃ x ∈ (Y : Set B.X), 2 ≤ V.data.a Y - V.pointOrbitRank x) →
    (optima V.data.e (inside (Y : Set B.X))).Finite

theorem Variation.arithmeticOptimaFinite_iff_drops {B : ModelObj} {r : ℕ}
    (V : Variation B.M r) (hB : B.M.StableOverAlgebraics) :
    V.ArithmeticOptimaFinite ↔ V.ArithmeticDropTest := by
  refine ⟨fun h _ ha _ _ => h _ ha,fun h A ha => ?_⟩
  letI := B.M.noetherian
  letI := B.M.t1
  have hc := B.M.isClosed_of_described (Chow.described_of_definedOverAlgebraics
    (B.M.coordinates_pos (Classical.arbitrary B.X)) ha)
  have hu : FiniteWith V.data.e (fun _ => True) A := by
    apply FiniteWith.of_components hc
    intro Y hY
    refine ⟨?_,fun _ _ => trivial⟩
    by_cases he : V.OrbitSpreadLE (Y : Set B.X) 1
    · exact V.finite_optima_of_componentOrbitSpread he.components Y.isClosed
    rw [V.orbitSpreadLE_iff] at he
    push Not at he
    obtain ⟨x,hx,hd⟩ := he
    have hp : 0 < V.data.p Y := by
      by_contra! hn
      have hp' : V.data.p Y = 0 := le_antisymm hn (Int.natCast_nonneg _)
      have hl : point x ≤ Y := singleton_subset_iff.mpr hx
      have hh := V.domain_eq_smooth B.smooth hl (V.group_eq_of_period_zero_smooth B.smooth hp' hl)
      rw [V.domain_point] at hh
      omega
    exact h Y (hB.component_defined hc ha hY) hp ⟨x,hx,by omega⟩
  exact hu.1

theorem ModelObj.countable_arithmetic_inputs (B : ModelObj) :
    {Y : Subvariety B.X | Chow.DefinedOverAlgebraics B.M.chow (Y : Set B.X)}.Countable := by
  apply ((Chow.described_countable B.M.chow).preimage (f := fun Y : Subvariety B.X => (Y : Set B.X))
    SetLike.coe_injective).mono
  exact fun _ h => Chow.described_of_definedOverAlgebraics (B.M.coordinates_pos (Classical.arbitrary B.X)) h

/-- A version stated solely with the absence of a period-zero integral subsystem. -/
theorem rationalWholeTest_iff_noFixedSubsystem : RationalWholeTest ↔
    ∀ (d : ℕ) (q : RationalPolynomial d) (hq : q ≠ 0),
      let B := obj (rationalMap d q) (rationalMap_ne hq)
      ∀ (W : WeightedVariation B.M 0) (z : B.X), W.V.FullMonodromyLie B.smooth z →
        (∀ x, W.V.monodromyDimension x = W.r) → W.V.NoFixedSubsystem →
        W.V.ArithmeticOptimaFinite := by
  refine ⟨fun h d q hq W _ _ _ _ => h.arithmetic _ (stable _ (rationalMap_algebraic q) _) W,fun h => ?_⟩
  apply rationalWholeTest_iff_moving.mpr
  exact fun d q hq W z hf hr hn _ _ _ _ =>
    h d q hq W z hf hr (hn.noFixedSubsystem (obj (rationalMap d q) (rationalMap_ne hq)).smooth)

end
end ZilberPink.Coordinates
