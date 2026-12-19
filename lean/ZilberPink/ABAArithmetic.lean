import ZilberPink.ABAPower
import ZilberPink.AAJMoving
import ZilberPink.AADTests
import ZilberPink.AAWParameter

/-!
# Reducing optimality to arithmetic inputs with full monodromy Lie algebra

The class of bases need only be closed under ordered powers
with projective parameter spaces. In particular one can keep
all bases classically compact.
-/

namespace ZilberPink.Coordinates

variable (P : ModelObj → Prop)

/-- Finiteness on arithmetic inputs of weight-zero systems whose
generic Lie algebra is attained by algebraic monodromy.
Small ranks and small generic domains can be omitted. -/
def FullLieArithmeticOn : Prop :=
  ∀ (B : ModelObj), P B → B.M.StableOverAlgebraics → ∀ (W : WeightedVariation B.M 0) (z : B.X),
    W.V.FullMonodromyLie B.smooth z → 4 ≤ W.r → 2 ≤ W.V.data.a (whole B.X) →
    ∀ A : Set B.X, Chow.DefinedOverAlgebraics B.M.chow A → (optima W.V.data.e (inside A)).Finite

/-- Projective parameters with arbitrary ordered repetitions of one base. -/
def ProjectivePowersClosed : Prop :=
  ∀ (B : ModelObj), P B → B.M.StableOverAlgebraics → ∀ (D : ModelObj) (i : ℕ), P (D.ambient.power B i)

theorem projectivePowersClosed_compact : ProjectivePowersClosed (fun B => B.M.ClassicallyCompact) :=
  fun B hk _ D i => D.ambient.power_compact B D.ambient_projective.classicallyCompact hk i

variable {P} (h : FullLieArithmeticOn P)

include h in
theorem FullLieArithmeticOn.finite (B : ModelObj) (hp : P B) (hB : B.M.StableOverAlgebraics)
    (W : WeightedVariation B.M 0) {z : B.X} (hw : W.V.FullMonodromyLie B.smooth z)
    {A : Set B.X} (ha : Chow.DefinedOverAlgebraics B.M.chow A) : (optima W.V.data.e (inside A)).Finite := by
  by_cases hd : W.V.data.a (whole B.X) ≤ 1
  · exact W.V.finiteOptima_of_orbitSpread (W.V.orbitSpreadLE_of_domain_le hd) A
      (B.M.isClosed_of_described (Chow.described_of_definedOverAlgebraics (B.M.coordinates_pos z) ha))
  have hr : 4 ≤ W.r := by
    by_contra! hh
    exact hd (W.V.domain_le_one_low_rank (by omega) _)
  exact h B hp hB W z hw hr (by omega) A ha

variable (hc : ProjectivePowersClosed P)

include h hc in
theorem FullLieArithmeticOn.joint (B : ModelObj) (hp : P B) (hB : B.M.StableOverAlgebraics)
    {w : ℤ} (W : WeightedVariation B.M w) : B.ArithmeticJointFinite W := by
  let z := Classical.arbitrary B.X
  obtain ⟨S⟩ := W.V.exists_monodromySplit_smooth B.smooth z
  apply (B.arithmeticJointFinite_iff_moving hB W S).mpr
  apply (B.arithmeticJointFinite_iff_ambient S.moving.weighted hB).mpr
  intro D i A ha
  let x := Classical.arbitrary (D.ambient.power B i).X
  exact h.finite (D.ambient.power B i) (hc B hp hB D i) (D.ambient.power_stable B D.ambient_stable hB i)
    (D.ambient.joint B S.moving.weighted i) (D.ambient.joint_fullMonodromyLie B S.moving.weighted S.fullLie i x) ha

include h hc in
theorem FullLieArithmeticOn.finiteOptima (B : ModelObj) (hp : P B) (hB : B.M.StableOverAlgebraics)
    {r : ℕ} (V : Variation B.M r) : V.FiniteOptima :=
  (ModelObj.ArithmeticPullbacks.id hB V.asWeighted).finiteOptima hB (h.joint hc B hp hB V.asWeighted)

include hc in
theorem fullLieArithmeticOn_iff_finiteOptima :
    FullLieArithmeticOn P ↔ ∀ B : ModelObj, P B → B.M.StableOverAlgebraics →
      ∀ (r : ℕ) (V : Variation B.M r), V.FiniteOptima := by
  refine ⟨fun h B hp hB _ V => h.finiteOptima hc B hp hB V, fun h B hp hB W z _ _ _ A hA => ?_⟩
  exact h B hp hB W.r W.V A
    (B.M.isClosed_of_described (Chow.described_of_definedOverAlgebraics (B.M.coordinates_pos z) hA))

theorem compact_fullLieArithmeticOn_iff :
    FullLieArithmeticOn (fun B => B.M.ClassicallyCompact) ↔
      ∀ B : ModelObj, B.M.ClassicallyCompact → B.M.StableOverAlgebraics →
        ∀ (r : ℕ) (V : Variation B.M r), V.FiniteOptima :=
  fullLieArithmeticOn_iff_finiteOptima projectivePowersClosed_compact

end ZilberPink.Coordinates
