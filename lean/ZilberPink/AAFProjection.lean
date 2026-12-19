import ZilberPink.NFMonodromy
import ZilberPink.MLSemisimple

/-!
# Projection onto a monodromy-stable subspace

The projection commutes with all loops. Its complement
does not have to respect the Hodge decomposition.
-/

namespace ZilberPink.Coordinates.Variation

open Set

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (hs : M.Smooth) (z : X)

include hs

theorem exists_loop_projection (U : Submodule ℂ (Vec r))
    (hu : ∀ e ∈ V.monodromyGroup z, MapsTo e.l.mulVec U U) :
    ∃ P : Mat r, (∀ v, P.mulVec v ∈ U) ∧ (∀ v ∈ U, P.mulVec v = v) ∧
      ∀ e ∈ V.monodromyGroup z, e.l * P = P * e.l := by
  obtain ⟨W,h,hW⟩ := V.exists_monodromy_complement (V.normalMonodromy_smooth hs z) U hu
  let f := U.projection W h
  let P := LinearMap.toMatrix' f
  have he (v : Vec r) : P.mulVec v = f v := LinearMap.toMatrix'_mulVec _ _
  have hl (v : Vec r) (hv : v ∈ U) : P.mulVec v = v :=
    (he v).trans (Submodule.projection_apply_left h ⟨v,hv⟩)
  have hr (v : Vec r) (hv : v ∈ W) : P.mulVec v = 0 :=
    (he v).trans ((Submodule.projection_apply_eq_zero_iff h).mpr hv)
  refine ⟨P, fun v => by rw [he]; exact Submodule.projection_apply_mem h v, hl, fun e he' => ?_⟩
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  have ht : v ∈ U ⊔ W := by rw [h.sup_eq_top]; trivial
  obtain ⟨u,h₁,w,h₂,rfl⟩ := Submodule.mem_sup.mp ht
  simp only [← Matrix.mulVec_mulVec, Matrix.mulVec_add, hl _ h₁, hr _ h₂, add_zero,
    hl _ (hu e he' h₁), hr _ (hW e he' h₂), Matrix.mulVec_zero]

end ZilberPink.Coordinates.Variation
