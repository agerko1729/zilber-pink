import ZilberPink.IntegralZilberPink

/-!
# Passage from a variation to a sheaf preserves both atypicality tests
-/

namespace ZilberPink.Coordinates.Variation

open Function Set Filter
open scoped Topology
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
  {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
  {Γ : Subgroup (RationalChange r)}

variable [IrreducibleSpace X] {V : Variation M r} {x z : X}

variable (V : Variation M r) (hs : M.Smooth)

def toIntegral : StalkVariation M r := (V.toSheaf hs).toStalk

theorem integral_orbit : (V.toIntegral hs).atlas.data.a = V.data.a :=
  (V.toIntegral hs).splitting_orbit (V.toIntegral hs).exists_splitting.choose_spec (V.toSheaf hs).splits_toStalk

theorem integral_period : (V.toIntegral hs).atlas.data.p = V.data.p :=
  (V.toIntegral hs).splitting_period (V.toIntegral hs).exists_splitting.choose_spec (V.toSheaf hs).splits_toStalk hs

theorem integral_numerical : (V.toIntegral hs).atlas.data.numerical = V.data.numerical :=
  (V.toIntegral hs).splitting_numerical (V.toIntegral hs).exists_splitting.choose_spec (V.toSheaf hs).splits_toStalk hs

theorem integral_monodromy (z : X) : (V.toIntegral hs).atlas.monodromyGroup z = V.monodromyGroup z :=
  (V.toIntegral hs).splitting_monodromy (V.toIntegral hs).exists_splitting.choose_spec (V.toSheaf hs).splits_toStalk z

theorem integral_level (z : X) (Γ : Subgroup (RationalChange r)) :
    (V.toIntegral hs).atlas.ArithmeticLevel hs z Γ ↔ V.ArithmeticLevel hs z Γ :=
  (V.toIntegral hs).splitting_level (V.toIntegral hs).exists_splitting.choose_spec
    (V.toSheaf hs).splits_toStalk hs z Γ

theorem integral_atypical (h : (V.toIntegral hs).atlas.monodromyGroup z ≤ Γ) (k : V.monodromyGroup z ≤ Γ)
    (hl : (V.toIntegral hs).atlas.DomainLevel hs z Γ) :
    (V.toIntegral hs).atlas.atypicalByDimension h = V.atypicalByDimension k :=
  (V.toIntegral hs).splitting_atypical (V.toIntegral hs).exists_splitting.choose_spec
    (V.toSheaf hs).splits_toStalk h k hs hl
end
end ZilberPink.Coordinates.Variation
