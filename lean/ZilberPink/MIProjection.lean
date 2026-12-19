import ZilberPink.MIAction
import ZilberPink.TRGenericGroup

/-!
# Images of subsystem groups

The induced action gives the subsystem's full generic group
and Lie algebra. On algebraic monodromy the induced action
maps into subsystem monodromy by transport and closure in GL.
-/

namespace ZilberPink.Coordinates.Variation.Subsystem

open Set EndHodge
open scoped Matrix.Norms.Elementwise

variable {X : Type} [TopologicalSpace X] {n r s : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {z : X} {E : IntegralEmbedding (r * r) s}
    (D : V.endomorphisms.Subsystem E) {U : Submodule ℂ (Mat r)} (hE : E.space = subspace U)

theorem Ad_transport {x y : X} (γ : Path (M.point x) (M.point y)) :
    E.Ad (V.transportChange γ).l = (D.variation.transportChange γ).l := by
  rw [E.Ad_apply, ← V.end_transport, Matrix.mul_assoc, ← D.intertwine_transport, ← Matrix.mul_assoc, E.LA,
    Matrix.one_mul]

theorem Ad_torus {i x : X} (hi : x ∈ V.patch i) {a : ℂ} (ha : a ≠ 0) :
    E.Ad (torusOperator V.weight V.label (V.H i x) a) = torusOperator 0 D.label (D.H i x) a := by
  have he := D.compatible i x hi a ha
  change E.A * _ = torusOperator 0 (EndHodge.label V.label) (action (V.H i x)) a * E.A at he
  rw [E.Ad_apply, action_torusOperator _ _ (V.polarized _ _ hi).basis ha, Matrix.mul_assoc, ← he,
    ← Matrix.mul_assoc, E.LA, Matrix.one_mul]

include hE

theorem Ad_maps_algebraicMonodromy (z : X) : MapsTo E.Ad (V.algebraicMonodromy z) (D.variation.algebraicMonodromy z) := by
  have hG := V.rational_algebraicMonodromy z
  have hr := IntegralEmbedding.regularHom_Ad hE hG (D.algebraicMonodromy_le_normalizer hE z)
  apply (D.variation.rational_algebraicMonodromy z).mapsTo_frameClosure hr.regular
  · rintro _ ⟨e, _, rfl⟩
    exact e.det_left_ne_zero
  · exact fun _ ha => hr.det_ne hG ha
  · rintro _ ⟨_, ⟨γ, rfl⟩, rfl⟩
    rw [D.Ad_transport]
    exact mem_matrixClosure _ ⟨γ, rfl⟩

theorem map_monodromy_lie_le (z : X) :
    (lieSpace (V.rational_algebraicMonodromy z)).map E.ad ≤ lieSpace (D.variation.rational_algebraicMonodromy z) := by
  have hr := IntegralEmbedding.regularHom_Ad hE (V.rational_algebraicMonodromy z)
    (D.algebraicMonodromy_le_normalizer hE z)
  rw [← E.fderiv_Ad]
  rintro _ ⟨A, hA, rfl⟩
  exact hr.maps_lie_of_mapsTo (D.Ad_maps_algebraicMonodromy hE z) hA

theorem Ad_image_markedGroup {i x : X} (hi : x ∈ V.patch i) :
    E.Ad '' V.markedGroup i x = D.variation.markedGroup i x := by
  have hG := V.markedGroup_rational hi
  have hr := IntegralEmbedding.regularHom_Ad hE hG (D.markedGroup_le_normalizer hE hi)
  exact hr.image_pointGroup (V.polarized _ _ hi).basis (D.basis i x hi) (fun _ ha => D.Ad_torus hi ha)

variable [IrreducibleSpace X]

theorem Ad_image_genericGroup (hs : M.Smooth) (z : X) : E.Ad '' V.genericGroup z = D.variation.genericGroup z := by
  have hw := (D.variation.exists_genericGroup_near hs (V.openPatch z z (V.covers z))).1
  obtain ⟨hv, y, hy, hi, he⟩ := V.exists_genericGroup_near hs hw
  apply Subset.antisymm
  · rw [← he, D.Ad_image_markedGroup hE hi]
    exact (hy (mem_univ y)).2
  obtain ⟨_, t, ht, _, he'⟩ := D.variation.exists_genericGroup_near hs hv
  rw [← he', ← D.Ad_image_markedGroup hE (ht (mem_univ t)).1]
  exact image_mono (ht (mem_univ t)).2

theorem map_generic_lie (hs : M.Smooth) (z : X) :
    (lieSpace (V.rational_genericGroup hs z)).map E.ad = lieSpace (D.variation.rational_genericGroup hs z) := by
  have hG := V.rational_genericGroup hs z
  have hr := IntegralEmbedding.regularHom_Ad hE hG (D.genericGroup_le_normalizer hE hs z)
  have he := D.Ad_image_genericGroup hE hs z
  have hp : (MatrixWords.vanishing (V.genericGroup z)).IsPrime := by
    obtain ⟨_, _, _, hi, hh⟩ := V.exists_genericGroup_near hs (V.openPatch z z (V.covers z))
    rw [← hh]
    exact MatrixWords.prime_pointGroup _ _ (V.polarized _ _ hi).basis
  rw [← E.fderiv_Ad]
  exact hr.map_lieSpace_of_dense hG hp (D.variation.rational_genericGroup hs z)
    (fun _ hT => he.subset ⟨_, hT, rfl⟩) (by rw [he]; exact MatrixWords.subset_affine _)

end ZilberPink.Coordinates.Variation.Subsystem
