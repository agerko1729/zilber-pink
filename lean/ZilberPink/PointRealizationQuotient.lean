import ZilberPink.PointRealizationLie
import ZilberPink.PointRealizationAdjoint
import ZilberPink.MRMoving

/-!
# The moving adjoint realizes a full loop target

The comparison is a rational Hodge quotient in the based
markings. The argument of `LoopMap.moving_subquotient`
now applies to the actual monodromy Lie algebra.
-/

namespace ZilberPink.Coordinates.Variation.LoopMap

open HodgeSum

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r s : ℕ}
    {M : ProjectiveModel X n} {hs : M.Smooth}
    {V : Variation M r} {W : Variation M s} {z : X} {F : Mat r →ₗ[ℂ] Mat s}
    (h : V.LoopMap W z F) (hw : V.weight = W.weight) (hW : W.FullMonodromyLie hs z)
    (E : V.MonodromySplit hs z) (D : W.MonodromySplit hs z)

include h hw hW

theorem moving_quotient_of_full :
    E.moving.variation.LocalHodgeQuotient D.moving.variation := by
  let U := V.directSum W hw
  let A := V.based hs z
  let B := W.based hs z
  let C := U.based hs z
  obtain ⟨P,hP⟩ := E.E.exists_adjoint_quotient D.E (J := lieSpace (V.rational_algebraicMonodromy z))
    E.monodromy F (fun σ _ hv => (h.rational σ (V.lie_le_loopSpan z hv)).2)
    (by rw [h.map_monodromy_lie hW]; exact D.monodromy)
  refine ⟨rfl,fun i => ⟨i,i,P,?_⟩⟩
  apply ((A.openPatch _ _ (A.covers i)).and
    ((B.openPatch _ _ (B.covers i)).and (C.openPatch _ _ (C.covers i)))).mono
  rintro x ⟨ha,hb,hc⟩
  refine ⟨ha,hb,fun t ht => ?_⟩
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
