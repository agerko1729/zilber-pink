import ZilberPink.NFFixedPart

/-!
# The rational Hodge subspace of vectors with finite monodromy orbit

Addition and scalar multiplication preserve finiteness of orbits.
The loop matrices are rational, so the subspace is defined over
the rationals. Its stability under the torus on a smooth base
follows from the theorem of the fixed part.
-/

namespace ZilberPink.Coordinates.Variation

open Set
noncomputable section

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (x : X)

def finiteOrbitSpace : Submodule ℂ (Vec r) where
  carrier := {v | V.FiniteMonodromyOrbit x v}
  zero_mem' := by
    apply (finite_singleton (0 : Vec r)).subset
    rintro _ ⟨e,_,rfl⟩
    exact Matrix.mulVec_zero _
  add_mem' := by
    intro v u hv hu
    change V.FiniteMonodromyOrbit x v at hv
    change V.FiniteMonodromyOrbit x u at hu
    refine ((hv.prod hu).image (fun t => t.1 + t.2)).subset ?_
    rintro _ ⟨e,he,rfl⟩
    exact ⟨(e.l.mulVec v,e.l.mulVec u),⟨⟨e,he,rfl⟩,⟨e,he,rfl⟩⟩,(Matrix.mulVec_add e.l v u).symm⟩
  smul_mem' := by
    intro c v hv
    change V.FiniteMonodromyOrbit x v at hv
    refine (hv.image (c • ·)).subset ?_
    rintro _ ⟨e,he,rfl⟩
    exact ⟨_,⟨e,he,rfl⟩,(Matrix.mulVec_smul e.l c v).symm⟩

theorem rational_finiteOrbitSpace (σ : ℂ ≃+* ℂ) (v : Vec r) (hv : v ∈ V.finiteOrbitSpace x) :
    σ ∘ v ∈ V.finiteOrbitSpace x := by
  change V.FiniteMonodromyOrbit x v at hv
  refine (hv.image (fun w => σ ∘ w)).subset ?_
  rintro _ ⟨e,he,rfl⟩
  refine ⟨_,⟨e,he,rfl⟩,?_⟩
  funext i
  have h (j : Fin r) : σ (e.l i j) = e.l i j := by
    obtain ⟨q,hq⟩ := e.l_rat i j
    rw [←hq,map_ratCast]
  simp only [Function.comp_apply, Matrix.mulVec, dotProduct, map_sum, map_mul, h]

theorem torus_finiteOrbitSpace [IrreducibleSpace X] (hs : M.Smooth) (z : ℂ) :
    MapsTo (torusOperator V.weight V.label (V.H x x) z).mulVec (V.finiteOrbitSpace x) (V.finiteOrbitSpace x) :=
  fun _ h => V.finiteOrbit_torusOperator_smooth hs h z

end
end ZilberPink.Coordinates.Variation
