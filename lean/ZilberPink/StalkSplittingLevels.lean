import ZilberPink.StalkSplittingGroups

/-!
# Admissible levels do not depend on the splitting basis
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}

namespace StalkVariation

variable (D : StalkVariation M r) {H K : X → X → Mat r} (h : D.Splits H) (k : D.Splits K)

variable [IrreducibleSpace X] (hs : M.Smooth) (z : X) (Γ : Subgroup (RationalChange r))

theorem splitting_integral :
    (D.system h).integralGenericGroup hs z = (D.system k).integralGenericGroup hs z := by
  ext e
  rw [Variation.mem_integralGenericGroup,Variation.mem_integralGenericGroup,D.splitting_genericGroup h k]

omit [IrreducibleSpace X] in
theorem splitting_stabilizer : (D.system h).domainStabilizer z = (D.system k).domainStabilizer z := by
  apply SetLike.coe_injective
  exact congrArg (fun A : Set (polarizedFrames D.weight D.label (D.Q z)) =>
    {e : RationalChange r | ∀ B, e.l * B ∈ DomainQuotient.frames A ↔ B ∈ DomainQuotient.frames A})
    (D.splitting_domain h k z)

theorem splitting_level :
    (D.system h).ArithmeticLevel hs z Γ ↔ (D.system k).ArithmeticLevel hs z Γ := by
  simp only [Variation.ArithmeticLevel,Variation.integralDomainGroup,Variation.preservesDomain_iff,
    D.splitting_integral h k,D.splitting_stabilizer h k]

theorem splitting_domainLevel :
    (D.system h).DomainLevel hs z Γ ↔ (D.system k).DomainLevel hs z Γ := by
  simp only [Variation.DomainLevel,Variation.preservesDomain_iff,D.splitting_integral h k,D.splitting_stabilizer h k]

end StalkVariation
end
end ZilberPink.Coordinates
