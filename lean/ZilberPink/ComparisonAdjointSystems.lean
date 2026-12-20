import ZilberPink.ComparisonAdjointQuotient
import ZilberPink.ComparisonTensorMoving
import ZilberPink.RationalPowerTraces

/-!
# From representations to linear Hodge quotients

The full generic adjoint preserves orbit ranks on every
subvariety. The moving adjoint also comes from a linear
quotient, whether or not monodromy is full.
-/

namespace ZilberPink.Coordinates.Variation

open EndHodge
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r s l : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {W : Variation M s} {hs : M.Smooth} {z : X} {F : IntegralEmbedding (s*s) l}

theorem Subsystem.generic_orbit (B : (W.based hs z).endomorphisms.Subsystem F)
    (hb : F.space = lieSubspace (W.rational_genericGroup hs z)) : B.variation.data.a = W.data.a := by
  apply funext
  apply W.orbit_of_contains_derived hs z B
  rw [hb]
  exact fun _ hv => (W.rational_genericGroup hs z).derivedSpan_le hv

namespace LocalHodgeRepresentation

theorem generic_end_quotient (h : V.LocalHodgeRepresentation W)
    (B : (W.based hs z).endomorphisms.Subsystem F) (hb : F.space = lieSubspace (W.rational_genericGroup hs z)) :
    V.endomorphisms.LocalHodgeQuotient B.variation := by
  obtain ⟨_,_,ha,⟨A⟩⟩ := V.exists_adjointSubsystem hs z
  exact (V.endSubsystem_subobject hs z A).quotient.trans (h.generic_quotient A B ha hb)

theorem moving_end_quotient (h : V.LocalHodgeRepresentation W) (D : W.MonodromySplit hs z) :
    V.endomorphisms.LocalHodgeQuotient D.moving.variation := by
  obtain ⟨B⟩ := D.moving.variation.exists_monodromySplit_smooth hs z
  have he : B.E.space = lieSubspace (D.moving.variation.rational_genericGroup hs z) := by
    rw [B.monodromy]
    change subspace (lieSpace (D.moving.variation.rational_algebraicMonodromy z)) = _
    exact congrArg subspace D.fullLie
  exact ((h.trans (W.endSubsystem_representation hs z D.moving)).generic_end_quotient B.moving he).trans
    (D.moving_subobject B).quotient

theorem generic_intrinsic_of_mark (h : V.LocalHodgeRepresentation W)
    (B : (W.based hs z).endomorphisms.Subsystem F) (hb : F.space = lieSubspace (W.rational_genericGroup hs z)) (u : X) :
    ∃ d : ℕ, ∀ (Z : Subvariety X) (t : V.GenericMark u Z), B.variation.intrinsicHeight Z ≤ (2+t.height)^d :=
  intrinsic_of_end_quotient hs (h.generic_end_quotient B hb) u

theorem moving_intrinsic_of_mark (h : V.LocalHodgeRepresentation W) (D : W.MonodromySplit hs z) (u : X) :
    ∃ d : ℕ, ∀ (Z : Subvariety X) (t : V.GenericMark u Z), D.moving.variation.intrinsicHeight Z ≤ (2+t.height)^d :=
  intrinsic_of_end_quotient hs (h.moving_end_quotient D) u

end LocalHodgeRepresentation
end
end ZilberPink.Coordinates.Variation
