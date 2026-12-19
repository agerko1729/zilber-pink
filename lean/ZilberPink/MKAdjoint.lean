import ZilberPink.MKPeriod
import ZilberPink.TRComposition
import ZilberPink.AREndHodge
import ZilberPink.MOSmall

/-!
# Numerical emptiness at full moving period rank

Representations on the endomorphisms and their subsystems
are local in the original flat markings. For a derived or
monodromy splitting, the orbit of the joint variation is
bounded by the sum of the two individual orbit dimensions.
-/

namespace ZilberPink.Coordinates.Variation

open Set

variable {X : Type} [TopologicalSpace X] {n r s : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r)

theorem representation_endomorphisms : V.LocalHodgeRepresentation V.endomorphisms := by
  intro x
  refine ⟨x, x, EndHodge.action, (V.openPatch x x (V.covers x)).mono ?_⟩
  intro y hy
  exact ⟨hy, hy, EndHodge.regularHom (V.markedGroup_rational hy),
    fun _ hz => EndHodge.action_torusOperator _ _ (V.polarized _ _ hy).basis hz⟩

variable [IrreducibleSpace X] (hs : M.Smooth) (z : X)

theorem endSubsystem_representation {E : IntegralEmbedding (r * r) s}
    (D : (V.based hs z).endomorphisms.Subsystem E) : V.LocalHodgeRepresentation D.variation :=
  V.representation_endomorphisms.trans (V.endSubsystem_subobject hs z D).quotient.representation

variable {V hs z} {C : Variation M s}

theorem LocalHodgeRepresentation.chosenImageNumerical_empty (h : V.LocalHodgeRepresentation C)
    (hs : M.Smooth) (hp : C.data.p (whole X) = 0)
    (ha : V.data.a (whole X) ≤ V.data.p (whole X) + C.data.a (whole X))
    {Γ : Subgroup (RationalChange r)} (hΓ : V.monodromyGroup z ≤ Γ) :
    V.chosenImageNumerical hΓ = ∅ := by
  rw [V.chosenImageNumerical_eq, V.imageNumerical_eq_smooth hs, h.numerical_empty hs hp ha]

namespace DerivedSplit

variable (D : V.DerivedSplit hs z)

theorem period_le_moving (Z : Subvariety X) : V.data.p Z ≤ D.moving.variation.data.a Z := by
  have hl := (V.endSubsystem_representation hs z D.fixed).period_add_orbit_le hs D.zero Z
  have hu := D.moving.variation.directSum_domain_le D.fixed.variation rfl Z
  have hh := D.fixed.variation.domain_eq_smooth hs (le_whole Z)
    (D.fixed.variation.group_eq_of_period_zero_smooth hs D.zero (le_whole Z))
  change D.joint.V.data.a Z ≤ _ at hu
  rw [D.orbit, hh] at hu
  omega

theorem numerical_empty_of_full_moving (ha : D.moving.variation.data.a (whole X) ≤ V.data.p (whole X)) :
    V.data.numerical = ∅ := by
  apply (V.endSubsystem_representation hs z D.fixed).numerical_empty hs D.zero
  rw [← D.orbit (whole X)]
  exact (D.moving.variation.directSum_domain_le D.fixed.variation rfl _).trans (add_le_add_left ha _)

end DerivedSplit

namespace MonodromySplit

variable (D : V.MonodromySplit hs z)

theorem period_le_moving (Z : Subvariety X) : V.data.p Z ≤ D.moving.variation.data.a Z := by
  have hl := (V.endSubsystem_representation hs z D.fixed).period_add_orbit_le hs D.zero Z
  have hu := D.moving.variation.directSum_domain_le D.fixed.variation rfl Z
  have hh := D.fixed.variation.domain_eq_smooth hs (le_whole Z)
    (D.fixed.variation.group_eq_of_period_zero_smooth hs D.zero (le_whole Z))
  change D.joint.V.data.a Z ≤ _ at hu
  rw [D.orbit, hh] at hu
  omega

theorem numerical_empty_of_full_moving (ha : D.moving.variation.data.a (whole X) ≤ V.data.p (whole X)) :
    V.data.numerical = ∅ := by
  apply (V.endSubsystem_representation hs z D.fixed).numerical_empty hs D.zero
  rw [← D.orbit (whole X)]
  exact (D.moving.variation.directSum_domain_le D.fixed.variation rfl _).trans (add_le_add_left ha _)

end MonodromySplit
end ZilberPink.Coordinates.Variation
