import ZilberPink.StalkSplittingImage
import ZilberPink.StalkZilberPinkReduction

/-!
# Independence of the atypical locus from the pointwise splitting at a fixed level
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}

namespace StalkVariation

variable (D : StalkVariation M r) {H K : X → X → Mat r} (h : D.Splits H) (k : D.Splits K)

variable [IrreducibleSpace X] {z : X} {Γ : Subgroup (RationalChange r)}
    (hh : (D.system h).monodromyGroup z ≤ Γ) (hk : (D.system k).monodromyGroup z ≤ Γ)

variable (hs : M.Smooth)
include hs

theorem splitting_special : (D.system h).data.special = (D.system k).data.special :=
  (D.system h).special_eq_of_orbit_shift hs (c := 0) fun Y =>
    (congrFun (D.splitting_orbit h k) Y).trans (add_zero _).symm

theorem splitting_numerical : (D.system h).data.numerical = (D.system k).data.numerical := by
  have hd : (D.system h).data.δ = (D.system k).data.δ :=
    funext fun Y => congrArg₂ (· - ·) (congrFun (D.splitting_orbit h k) Y) (congrFun (D.splitting_period h k hs) Y)
  ext Y
  change (Y ∈ (D.system h).data.special ∧ (D.system h).data.δ Y < (D.system h).data.δ (whole X)) ↔
    (Y ∈ (D.system k).data.special ∧ (D.system k).data.δ Y < (D.system k).data.δ (whole X))
  rw [hd,D.splitting_special h k hs]

theorem splitting_atypical (hl : (D.system h).DomainLevel hs z Γ) :
    (D.system h).atypicalByDimension hh = (D.system k).atypicalByDimension hk := by
  rw [(D.system h).atypicalByDimension_eq hs hh hl,
    (D.system k).atypicalByDimension_eq hs hk ((D.splitting_domainLevel h k hs z Γ).mp hl)]
  simp only [Variation.chosenCombined,Variation.chosenImageNumerical_eq,Variation.imageNumerical_eq_smooth _ hs,
    Variation.pathSpecial_eq_smooth _ hs]
  rw [D.splitting_map h k hh hk,D.splitting_singular h k hh hk,D.splitting_numerical h k hs,D.splitting_special h k hs]
  rfl

end StalkVariation
end
end ZilberPink.Coordinates
