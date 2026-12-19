import ZilberPink.MRLift
import ZilberPink.MRBased
import ZilberPink.TSVariation
import ZilberPink.MMIdentification

/-!
# A loop-matrix comparison realizes the moving adjoint

For two existing variations of the same weight, a single
linear map identifying their matrices on all based loops
gives a Hodge subquotient on the moving adjoint. The map
itself need not preserve the Hodge filtrations.
-/

namespace ZilberPink.Coordinates.Variation

open HodgeSum

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r s : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {W : Variation M s} {hs : M.Smooth} {z : X}
    {F : Mat r →ₗ[ℂ] Mat s} (h : V.LoopMap W z F) (hw : V.weight = W.weight)
    (D : W.MonodromySplit hs z)

include h hw in
theorem LoopMap.moving_subquotient :
    (V.based hs z).endomorphisms.LocalTensorSubquotient D.moving.variation := by
  let U := V.directSum W hw
  let A := V.based hs z
  let B := W.based hs z
  let C := U.based hs z
  obtain ⟨P, hP⟩ := h.exists_adjoint hs hw D.monodromy
  intro i
  refine ⟨i, i, _, .standard, P, ?_⟩
  apply ((A.openPatch _ _ (A.covers i)).and
    ((B.openPatch _ _ (B.covers i)).and (C.openPatch _ _ (C.covers i)))).mono
  rintro x ⟨ha, hb, hc⟩
  refine ⟨ha, hb, fun t ht => ?_⟩
  have hd := (A.polarized i x ha).basis
  have he := (B.polarized i x hb).basis
  have hu := U.based_torus_mem hs z hc ht
  change torusOperator V.weight (Fin.append V.label W.label) (C.H i x) t ∈ U.genericGroup z at hu
  rw [show C.H i x = block (A.H i x) (B.H i x) from V.directSum_based_H W hw hs z i x,
    torus_block _ _ _ hd he, show torusOperator V.weight W.label (B.H i x) t =
      torusOperator W.weight W.label (B.H i x) t by rw [hw]] at hu
  have hh := hP _ _ hu (W.based_torus_mem hs z hb ht)
  change P.Intertwines (EndHodge.action (torusOperator A.weight A.label (A.H i x) t))
    (D.E.Ad (torusOperator B.weight B.label (B.H i x) t)) at hh
  rw [EndHodge.action_torusOperator _ _ hd ht, D.moving.Ad_torus hb ht] at hh
  exact hh

include h hw in
theorem LoopMap.moving_representation : V.LocalHodgeRepresentation D.moving.variation :=
  (V.quotient_based hs z).representation.trans ((V.based hs z).representation_endomorphisms.trans
    (h.moving_subquotient hw D).representation)

/-- A moving adjoint is its own moving adjoint up to the rational
bracket isomorphism. Thus a loop comparison with it suffices. -/
theorem MonodromySplit.representation_of_loopMap (D : W.MonodromySplit hs z)
    {F : Mat r →ₗ[ℂ] Mat D.s} (h : V.LoopMap D.moving.variation z F) (hw : V.weight = 0) :
    V.LocalHodgeRepresentation D.moving.variation := by
  obtain ⟨B⟩ := D.moving.variation.exists_monodromySplit_smooth hs z
  exact (h.moving_representation hw B).trans (D.moving_representation B)

end ZilberPink.Coordinates.Variation
