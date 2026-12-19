import ZilberPink.ABDDescent
import ZilberPink.AAWConclusion

/-!
# Two sufficient arithmetic hypotheses on projective incidence powers
-/

namespace ZilberPink.Coordinates.ModelObj

variable (B : ModelObj) {w : ℤ} (W : WeightedVariation B.M w)

/-- Require the displacement and intrinsic height estimates only
on the indicated simultaneous incidence problems. -/
def ProjectivePowerEstimates : Prop :=
  ∀ (D : ModelObj) (R : D.ambient.X → Set B.X),
    Chow.DefinedOverAlgebraics (D.ambient.M.segre B.M).chow {t | t.snd ∈ R t.fst} →
    let i := (Order.height (whole D.ambient.X)).toNat + 1
    let A := (D.ambient.packed B).input R i
    let V := (D.ambient.joint B W i).V
    V.HasDisplacedPatches A ∧ V.HasIntrinsicEstimate A

variable {B W} (h : B.ProjectivePowerEstimates W) (hB : B.M.StableOverAlgebraics) (hk : B.M.ClassicallyCompact)
include h hB hk

theorem ProjectivePowerEstimates.inputs : B.ProjectivePowerInputs W := by
  intro D R hr i
  obtain ⟨hp,he⟩ := h D R hr
  exact hp.inputs (D.ambient.power B i).smooth (D.ambient.power_stable B D.ambient_stable hB i)
    (D.ambient.power_compact B D.ambient_projective.classicallyCompact hk i)
    (D.ambient.inputs_definedOverAlgebraics_of_relation B D.ambient_stable hB R hr i) he

theorem ProjectivePowerEstimates.finiteOptima : W.V.FiniteOptima :=
  B.finiteOptima_of_projectivePowerInputs W hB hk (h.inputs hB hk)

theorem ProjectivePowerEstimates.domainConclusion
    {z : B.X} {Γ : Subgroup (RationalChange W.r)} (hΓ : W.V.monodromyGroup z ≤ Γ)
    (hl : W.V.DomainLevel B.smooth z Γ) : W.V.ChosenConclusion hΓ (W.V.hodgeSingular hΓ) :=
  B.domainConclusion_of_projectivePowerInputs W hB hk (h.inputs hB hk) hΓ hl

omit h in
theorem arithmeticJointFinite_of_projective_estimates
    (he : ∀ (D : ModelObj) (i : ℕ) (A : Set (D.ambient.power B i).X),
      Chow.DefinedOverAlgebraics (D.ambient.power B i).M.chow A →
      let V := (D.ambient.joint B W i).V
      V.HasDisplacedPatches A ∧ V.HasIntrinsicEstimate A) : B.ArithmeticJointFinite W := by
  apply B.arithmeticJointFinite_of_compact_comparison W hB hk
  intro D i A hA
  obtain ⟨hp,hh⟩ := he D i A hA
  exact hp.inputs (D.ambient.power B i).smooth (D.ambient.power_stable B D.ambient_stable hB i)
    (D.ambient.power_compact B D.ambient_projective.classicallyCompact hk i) hA hh

end ZilberPink.Coordinates.ModelObj
