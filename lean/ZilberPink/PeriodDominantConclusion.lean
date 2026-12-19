import ZilberPink.PeriodDominantGeometry
import ZilberPink.BranchGeometry
import ZilberPink.PeriodCongruenceRealize

/-!
# Geometry at any level via a dominant parametrization
-/

namespace ZilberPink.Coordinates.Variation

open Function Set Filter
open scoped Topology
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
  {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
  {Γ : Subgroup (RationalChange r)}

variable [IrreducibleSpace X] {V : Variation M r} {x z : X}

theorem FreeDominant.geometry (h : V.FreeDominant) (hs : M.Smooth)
    (hΓ : V.monodromyGroup z ≤ Γ) (hl : V.DomainLevel hs z Γ) : V.DomainGeometry hΓ :=
  h.geometry_of_proper hs properSingularGeometry hΓ hl

theorem FreeDominant.conclusion (h : V.FreeDominant) (hs : M.Smooth)
    (hΓ : V.monodromyGroup z ≤ Γ) (hl : V.DomainLevel hs z Γ) (hj : CurveAndHigherJetTests) :
    V.ChosenConclusion hΓ (V.hodgeSingular hΓ) :=
  V.domainConclusion_of_finiteOptima hs hΓ (h.geometry hs hΓ hl) (hj.finiteOptima ⟨X,n,M,hs⟩ V)

theorem domainGeometry_free (V : Variation M r) (hs : M.Smooth) (hc : M.HasCrossingCover)
    (hΓ : V.monodromyGroup z ≤ Γ) (hl : V.DomainLevel hs z Γ)
    (hf : ∀ e ∈ V.monodromyGroup z, IsOfFinOrder e → e = 1) : V.DomainGeometry hΓ :=
  V.domainGeometry_of_free hs properSingularGeometry hΓ hl hc hf

end
end ZilberPink.Coordinates.Variation
