import ZilberPink.CharacterSections
import ZilberPink.YPBasis

/-!
# Composition of coverings over a locally simply connected base
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {f : X → Y} {g : Y → Z}

theorem covering_comp [LocPathConnectedSpace Z] (hb : PathCover.HasBasis Z)
    (hg : IsCoveringMap g) (hf : IsCoveringMap f) : IsCoveringMap (g ∘ f) := by
  intro z
  obtain ⟨U,_,ho,hm,hs⟩ := hb univ isOpen_univ z (mem_univ _)
  letI := hs.simplyConnectedSpace
  letI := ho.locPathConnectedSpace
  refine even_of_sections (hg.isLocalHomeomorph.comp hf.isLocalHomeomorph) ho hm fun a x hx => ?_
  let v : C(U,Z) := ⟨Subtype.val,continuous_subtype_val⟩
  obtain ⟨p,⟨hp,hg'⟩,hu⟩ := hg.existsUnique_continuousMap_lifts v a (f x) hx
  obtain ⟨q,⟨hq,hf'⟩,hu'⟩ := hf.existsUnique_continuousMap_lifts p a x hp.symm
  refine ⟨⟨q,fun t => (congrArg g (congrFun hf' t)).trans (congrFun hg' t)⟩,hq,fun s he => ?_⟩
  let e : C(U,Y) := ⟨f ∘ s.val,hf.continuous.comp s.val.continuous⟩
  have hh : e = p := hu e ⟨congrArg f he,funext s.2⟩
  exact Subtype.ext (hu' s.val ⟨he,congrArg (fun t : C(U,Y) => (t : U → Y)) hh⟩)

end
end ZilberPink.Energy.Characters
