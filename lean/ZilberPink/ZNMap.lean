import ZilberPink.YPTopology

/-!
# Functorial transport of based path classes

A continuous map of spaces induces an equivariant continuous
map of their based path spaces with the extension topology.
-/

namespace ZilberPink.PathCover

open Set Path.Homotopic.Quotient

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X,Y)) {w : X}

private theorem map_trans {x y z : X} (c : Path.Homotopic.Quotient x y) (d : Path.Homotopic.Quotient y z) :
    (c.trans d).map f = (c.map f).trans (d.map f) := by
  obtain ⟨γ,rfl⟩ := mk_surjective c
  obtain ⟨δ,rfl⟩ := mk_surjective d
  exact congrArg mk (γ.map_trans δ f.continuous)

noncomputable def imagePath (q : Total w) : Total (f w) := ⟨f q.proj,q.path.map f⟩

theorem imagePath_extend (q : Total w) {x : X} (γ : Path q.proj x) :
    imagePath f (extend q γ) = extend (imagePath f q) (γ.map f.continuous) := by
  change Total.mk (f x) ((q.path.trans (mk γ)).map f) = Total.mk (f x) ((q.path.map f).trans ((mk γ).map f))
  rw [map_trans]

theorem continuous_imagePath : Continuous (imagePath f (w := w)) := by
  refine continuous_def.mpr fun S hS q hq => ?_
  obtain ⟨U,ho,hu,he⟩ := hS _ hq
  refine ⟨f ⁻¹' U,ho.preimage f.continuous,hu,fun y γ hγ => ?_⟩
  change imagePath f (extend q γ) ∈ S
  rw [imagePath_extend]
  refine he _ _ ?_
  rintro _ ⟨t,rfl⟩
  exact hγ (mem_range_self t)

theorem imagePath_deck (a : FundamentalGroup X w) (q : Total w) :
    imagePath f (deck a q) = deck (FundamentalGroup.map f w a) (imagePath f q) := by
  change Total.mk (f q.proj) ((a.toPath.trans q.path).map f) =
    Total.mk (f q.proj) ((a.toPath.map f).trans (q.path.map f))
  rw [map_trans]

end ZilberPink.PathCover
