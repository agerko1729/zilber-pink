import ZilberPink.AACJoined
import ZilberPink.YPBasis

/-!
# Removing a closed exceptional locus

The lifted dense subset is path connected. A path from
the distinguished point to any point above the base
point projects to the prescribed loop class.
-/

namespace ZilberPink.PathCover

open Set Path.Homotopic.Quotient

variable {X : Type*} [TopologicalSpace X] {U : Set X}

theorem dense_surjective (hx : HasBasis X) (hd : Dense U) (hc : LocalPaths U) (z : U) :
    Function.Surjective (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(U,X)) z) := by
  intro a
  let x := z.val
  let p := point x
  let q := Total.mk x a.toPath
  have h := isCoveringMap hx x
  obtain ⟨γ, hγ⟩ := hc.lift hd h.isLocalHomeomorph (p := p) (q := q) z.property z.property
  let δ : Path z z :=
    { toFun := fun t => ⟨(γ t).proj, hγ t⟩
      continuous_toFun := (continuous_proj.comp γ.continuous).subtype_mk _
      source' := Subtype.ext (congrArg Total.proj γ.source)
      target' := Subtype.ext (congrArg Total.proj γ.target) }
  refine ⟨.fromPath (mk δ), ?_⟩
  have he := path_eq h p q (mk γ)
  change (mk γ).map ⟨Total.proj, h.continuous⟩ = (refl x).symm.trans a.toPath at he
  rw [show (refl x).symm = refl x from rfl, refl_trans] at he
  exact he

end ZilberPink.PathCover
