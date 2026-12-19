import ZilberPink.PeriodReachReduction
import ZilberPink.HorizontalJetConclusion

/-!
# Numerical finiteness from optimal finiteness on any smooth base
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}

namespace Variation

variable [IrreducibleSpace X] (V : Variation M r) (hs : M.Smooth)
    {z : X} {Γ : Subgroup (RationalChange r)} (hΓ : V.monodromyGroup z ≤ Γ)
include hs

theorem numerical_of_finiteOptima (hf : V.FiniteOptima) :
    FiniteLocus (V.chosenImageNumerical hΓ) ∧ locus (V.chosenImageNumerical hΓ) ≠ univ := by
  have he : inside (Set.univ : Set X) = univ := eq_univ_of_forall fun _ => subset_univ _
  have ht : V.chosenPeriodMap hΓ ⁻¹' ∅ ≠ univ := by
    intro he'
    have hh : z ∈ V.chosenPeriodMap hΓ ⁻¹' ∅ := he'.symm ▸ mem_univ z
    exact hh
  exact (V.chosenConclusion_of_finite_optima hΓ hs (V.closedTransported hs)
    ht (he ▸ hf _ isClosed_univ) (hf _ isClosed_empty)).1

theorem numerical_of_jets (hj : CurveAndHigherJetTests) :
    FiniteLocus (V.chosenImageNumerical hΓ) ∧ locus (V.chosenImageNumerical hΓ) ≠ univ :=
  V.numerical_of_finiteOptima hs hΓ (hj.finiteOptima ⟨X,n,M,hs⟩ V)

theorem chosen_of_jets_and_singular (hl : V.DomainLevel hs z Γ) (hj : CurveAndHigherJetTests)
    (hg : IsClosed (V.chosenPeriodMap hΓ ⁻¹' V.hodgeSingular hΓ)) :
    V.ChosenConclusion hΓ (V.hodgeSingular hΓ) :=
  V.domainConclusion_of_finiteOptima hs hΓ ((V.domainGeometry_iff_singular hs hΓ hl).mpr hg)
    (hj.finiteOptima ⟨X,n,M,hs⟩ V)

end Variation
end
end ZilberPink.Coordinates
