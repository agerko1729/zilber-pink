import ZilberPink.ComparisonTraceAction
import ZilberPink.AADArithmetic
import ZilberPink.ComparisonTensorMoving

/-!
# Linear Hodge quotients of moving Lie systems

A linear map relating the matrices of corresponding loops
at one marked point suffices, even across different weights.
Pass to the two adjoint actions before comparing the Hodge
tori. The bracket recovers each moving system from its own
moving adjoint.
-/

namespace ZilberPink.Coordinates.Variation

noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r s : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {W : Variation M s} {hs : M.Smooth} {z : X} {F : Mat r →ₗ[ℂ] Mat s}

theorem MonodromySplit.movingBracket_quotient (D : V.MonodromySplit hs z)
    (B : D.moving.variation.MonodromySplit hs z) :
    D.moving.variation.LocalHodgeQuotient B.moving.variation := by
  refine ⟨rfl,fun i => ?_⟩
  obtain ⟨P,hP⟩ := MTQuotient.exists_of_surjective (D.movingBracket B i)
    (D.movingBracket_rational B i) (D.movingBracket_bijective B i).2
  refine ⟨i,i,P,(B.moving.variation.openPatch i i (B.moving.variation.covers i)).mono fun x hx => ?_⟩
  refine ⟨D.moving.variation.connectedPatch_subset i hx,hx,fun t ht => ?_⟩
  rw [hP]
  exact D.movingBracket_torus B hx ht

theorem LoopMap.moving_quotient (h : V.LoopMap W z F) (E : V.MonodromySplit hs z) (D : W.MonodromySplit hs z) :
    E.moving.variation.LocalHodgeQuotient D.moving.variation := by
  obtain ⟨K,hK⟩ := h.exists_moving_loopMap E D
  obtain ⟨B⟩ := E.moving.variation.exists_monodromySplit_smooth hs z
  obtain ⟨A⟩ := D.moving.variation.exists_monodromySplit_smooth hs z
  exact (E.movingBracket_quotient B).trans
    ((hK.moving_quotient_of_full rfl D.fullLie B A).trans (D.moving_subobject A).quotient)

theorem LoopMap.end_quotient (h : V.LoopMap W z F) (D : W.MonodromySplit hs z) :
    V.endomorphisms.LocalHodgeQuotient D.moving.variation := by
  obtain ⟨E⟩ := V.exists_monodromySplit_smooth hs z
  exact (V.endSubsystem_subobject hs z E.moving).quotient.trans (h.moving_quotient E D)

theorem EqualLoopTraces.moving_quotient (h : V.EqualLoopTraces W) (E : V.MonodromySplit hs z)
    (D : W.MonodromySplit hs z) : E.moving.variation.LocalHodgeQuotient D.moving.variation := by
  obtain ⟨F,hF⟩ := V.exists_loopMap_of_trace W z hs (h z)
  exact hF.moving_quotient E D

theorem EqualLoopTraces.moving_orbit (h : V.EqualLoopTraces W) (E : V.MonodromySplit hs z)
    (D : W.MonodromySplit hs z) : E.moving.variation.data.a = D.moving.variation.data.a :=
  funext fun Y => le_antisymm ((h.symm.moving_quotient D E).representation.orbit_le Y)
    ((h.moving_quotient E D).representation.orbit_le Y)

theorem LoopMap.moving_intrinsicEstimate (h : V.LoopMap W z F) (D : W.MonodromySplit hs z)
    (hv : V.HasHeightComparison) (A : Set X) : D.moving.variation.HasIntrinsicEstimate A := by
  obtain ⟨d,hd⟩ := (h.end_quotient D).arithmetic_height hs (hv.endomorphisms hs)
  exact (D.moving.variation.hasIntrinsicEstimate_iff_polynomial A).mpr ⟨d,fun Z _ hZ => hd Z hZ⟩

end
end ZilberPink.Coordinates.Variation
