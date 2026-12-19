import ZilberPink.JointDominanceDetection

/-!
# The common-kernel test for simple monodromy

A normal subgroup either has finite image or accounts
for the entire simple complex monodromy Lie algebra.
-/

namespace ZilberPink.Coordinates.Variation

open Set
noncomputable section

variable {A : ModelObj} {r : ℕ} (V : Variation A.M r) (z : A.X)
    (K : Subgroup (A.M.Loops z)) [K.Normal]

def subgroupIdeal : LieIdeal ℂ (V.monodromyLie z) where
  toSubmodule := (V.subgroupLie z K).comap (V.monodromyLie z).toSubmodule.subtype
  lie_mem := by
    intro X Y hY
    exact V.subgroupLie_bracket z K X.property hY

variable [LieAlgebra.IsSimple ℂ (V.monodromyLie z)]

theorem finiteOn_or_subgroupLie_full : V.FiniteOn z K ∨ V.subgroupLie z K = lieSpace (V.rational_algebraicMonodromy z) := by
  have hle := V.subgroupLie_le z K
  rcases LieAlgebra.IsSimple.eq_bot_or_eq_top (V.subgroupIdeal z K) with he | he
  · left
    apply (V.finiteOn_iff_subgroupLie z K).mpr
    refine bot_unique fun X hx => ?_
    let Y : V.monodromyLie z := ⟨X,hle hx⟩
    have hy : Y ∈ V.subgroupIdeal z K := hx
    rw [he] at hy
    exact congrArg Subtype.val ((LieSubmodule.mem_bot _).mp hy)
  right
  refine le_antisymm hle fun X hx => ?_
  let Y : V.monodromyLie z := ⟨X,hx⟩
  change Y ∈ V.subgroupIdeal z K
  rw [he]
  trivial

theorem finiteOn_inter_iff_simple (J : Subgroup (A.M.Loops z)) [J.Normal] :
    V.FiniteOn z (K ⊓ J) ↔ V.FiniteOn z K ∨ V.FiniteOn z J := by
  constructor
  · intro h
    rcases V.finiteOn_or_subgroupLie_full z K with hK | hK
    · exact .inl hK
    right
    rw [V.finiteOn_iff_subgroupLie,V.subgroupLie_inf,hK,inf_eq_right.mpr (V.subgroupLie_le z J)] at h
    exact (V.finiteOn_iff_subgroupLie z J).mpr h
  rintro (h | h)
  · exact Set.Finite.subset h (image_mono (show (K ⊓ J : Subgroup _) ≤ K from inf_le_left))
  exact Set.Finite.subset h (image_mono (show (K ⊓ J : Subgroup _) ≤ J from inf_le_right))

end
end ZilberPink.Coordinates.Variation
