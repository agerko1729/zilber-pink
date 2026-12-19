import ZilberPink.AAWFiniteness
import ZilberPink.AAWFamily
import ZilberPink.CFConclusion

/-!
# Compact comparisons for complex inputs and period singularities

Only projective parameter spaces need to be tested. For a single
variation it is enough to test the incidence conditions in one
power per parameter. Testing all arithmetic subsets and all powers
also gives the unrestricted joint finiteness property.
-/

namespace ZilberPink.Coordinates.ModelObj

variable (B : ModelObj) {w : ℤ} (W : WeightedVariation B.M w)

def ProjectivePowerInputs : Prop :=
  ∀ (D : ModelObj) (R : D.ambient.X → Set B.X),
    Chow.DefinedOverAlgebraics (D.ambient.M.segre B.M).chow {t | t.snd ∈ R t.fst} →
    let i := (Order.height (whole D.ambient.X)).toNat + 1
    (D.ambient.joint B W i).V.CompactComparisonInputs ((D.ambient.packed B).input R i)

variable (hB : B.M.StableOverAlgebraics) (hk : B.M.ClassicallyCompact)

include hB hk in
theorem finiteOptima_of_projectivePowerInputs (h : B.ProjectivePowerInputs W) : W.V.FiniteOptima := by
  apply B.finiteOptima_of_projective_powers hB W
  intro D R hr i
  have hA := D.ambient.inputs_definedOverAlgebraics_of_relation B D.ambient_stable hB R hr i
  exact (h D R hr).finite_of_compact (D.ambient.power B i).smooth
    (D.ambient.power_stable B D.ambient_stable hB i) hA
    (D.ambient.power_compact B D.ambient_projective.classicallyCompact hk i)

include hB hk in
theorem domainConclusion_of_projectivePowerInputs (h : B.ProjectivePowerInputs W)
    {z : B.X} {Γ : Subgroup (RationalChange W.r)} (hΓ : W.V.monodromyGroup z ≤ Γ)
    (hl : W.V.DomainLevel B.smooth z Γ) : W.V.ChosenConclusion hΓ (W.V.hodgeSingular hΓ) :=
  W.V.domainConclusion_of_finiteOptima B.smooth hΓ (W.V.domainGeometry_compact B.smooth hΓ hl hk)
    (B.finiteOptima_of_projectivePowerInputs W hB hk h)

include hB hk in
theorem arithmeticJointFinite_of_compact_comparison
    (h : ∀ (D : ModelObj) (i : ℕ) (A : Set (D.ambient.power B i).X),
      Chow.DefinedOverAlgebraics (D.ambient.power B i).M.chow A →
        (D.ambient.joint B W i).V.CompactComparisonInputs A) : B.ArithmeticJointFinite W := by
  apply (B.arithmeticJointFinite_iff_ambient W hB).mpr
  intro D i A hA
  exact (h D i A hA).finite_of_compact (D.ambient.power B i).smooth
    (D.ambient.power_stable B D.ambient_stable hB i) hA
    (D.ambient.power_compact B D.ambient_projective.classicallyCompact hk i)

end ZilberPink.Coordinates.ModelObj
