import ZilberPink.MatchingLieInclusion
import ZilberPink.PointRealizationQuotient

/-!
# Faithful comparison on the Lie algebra gives a Hodge subobject

Apply the equivariance argument of `moving_quotient_of_full`
to an injective restriction. Neither monodromy group needs
to be the full generic group here.
-/

namespace ZilberPink.Coordinates.Variation.LoopMap

open HodgeSum Set
open scoped Matrix.Norms.Elementwise

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r s : ℕ}
    {M : ProjectiveModel X n} {hs : M.Smooth}
    {V : Variation M r} {W : Variation M s} {z : X} {F : Mat r →ₗ[ℂ] Mat s}
    (h : V.LoopMap W z F) (hw : V.weight = W.weight) (hi : InjOn F (lie (V.algebraicMonodromy z)))
    (E : V.MonodromySplit hs z) (D : W.MonodromySplit hs z)

include h hw hi

theorem moving_subobject_of_injOn :
    D.moving.variation.LocalHodgeSubobject E.moving.variation := by
  let U := V.directSum W hw
  let A := V.based hs z
  let B := W.based hs z
  let C := U.based hs z
  have hF : (fderiv ℂ F 1).toLinearMap = F := by
    change (fderiv ℂ (LinearMap.toContinuousLinearMap F) 1).toLinearMap = _
    rw [ContinuousLinearMap.fderiv]
    rfl
  have hk : (lieSpace (V.rational_algebraicMonodromy z)).map F ≤ lieSpace (W.rational_algebraicMonodromy z) := by
    rw [← hF]
    rintro _ ⟨T,hT,rfl⟩
    exact h.regularHom.maps_lie_of_mapsTo h.maps_algebraicMonodromy hT
  obtain ⟨P,hr,hj,hP⟩ := E.E.exists_adjoint_inclusion D.E (J := lieSpace (V.rational_algebraicMonodromy z))
    E.monodromy F (fun σ _ hv => (h.rational σ (V.lie_le_loopSpan z hv)).2)
    (by rw [D.monodromy]; exact fun _ hv => hk hv) hi
  refine ⟨rfl,fun i => ⟨i,i,P,hr,hj,?_⟩⟩
  apply ((A.openPatch _ _ (A.covers i)).and
    ((B.openPatch _ _ (B.covers i)).and (C.openPatch _ _ (C.covers i)))).mono
  rintro x ⟨ha,hb,hc⟩
  refine ⟨hb,ha,fun t ht => ?_⟩
  have hd := (A.polarized i x ha).basis
  have he := (B.polarized i x hb).basis
  have hu := U.based_torus_mem hs z hc ht
  change torusOperator V.weight (Fin.append V.label W.label) (C.H i x) t ∈ U.genericGroup z at hu
  rw [show C.H i x = block (A.H i x) (B.H i x) from V.directSum_based_H W hw hs z i x,
    torus_block _ _ _ hd he,show torusOperator V.weight W.label (B.H i x) t =
      torusOperator W.weight W.label (B.H i x) t by rw [hw]] at hu
  have hk := (V.rational_algebraicMonodromy z).groupNormalizer_le
    (V.normalMonodromy_smooth hs z (V.based_torus_mem hs z ha ht))
  have hh := hP (torusOperator A.weight A.label (A.H i x) t)
    (torusOperator B.weight B.label (B.H i x) t) fun T hT =>
      ⟨hk.2 T hT,(h.equivariant hw hs hu (V.lie_le_loopSpan z hT)).2⟩
  rw [E.moving.Ad_torus ha ht,D.moving.Ad_torus hb ht] at hh
  exact hh

end ZilberPink.Coordinates.Variation.LoopMap
