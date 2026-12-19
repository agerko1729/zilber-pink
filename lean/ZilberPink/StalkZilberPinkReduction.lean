import ZilberPink.StalkZilberPink

/-!
# One splitting and one level for each input system suffice
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

theorem StalkOneLevel.immersive (h : StalkOneLevel) : ImmersiveNonDensity := by
  intro B r V _ _ he _ _ _
  let W := V.toSheaf B.smooth
  let D := W.toStalk
  obtain ⟨H,hH,z,Γ,hΓ,hl,hu⟩ := h B r D
  let T := (D.charts hH).variation
  rw [T.atypicalByDimension_eq B.smooth hΓ hl] at hu
  have ht := Variation.openOrbitBound_of_numerical_nondense B.smooth (T.nondense_of_combined hΓ hl hu)
  have hf : V.OpenOrbitBound := ht.representation B.smooth (D.splitting_quotient hH W.splits_toStalk).representation
  exact hf.nondense he

/-- Both sides are universal over systems. This argument does not
identify the singularities at two levels of a single system. -/
theorem stalkZilberPink_iff_one_level : StalkZilberPinkConjecture ↔ StalkOneLevel :=
  ⟨StalkZilberPinkConjecture.oneLevel,fun h =>
    stalkZilberPink_iff.mpr (zilberPink_iff_immersive_nondensity.mpr h.immersive)⟩

theorem stalkZilberPink_iff_moving : StalkZilberPinkConjecture ↔ MovingGenericBound :=
  stalkZilberPink_iff.trans zilberPink_iff_moving_generic_bound

/-- The arithmetic realization and the required quantitative
comparisons on its ordinary powers are open premises. -/
theorem stalkZilberPink_of_jets (h : MovingJetTests) : StalkZilberPinkConjecture :=
  stalkZilberPink_iff.mpr (zilberPink_of_moving_jets h)
end
end ZilberPink.Coordinates
