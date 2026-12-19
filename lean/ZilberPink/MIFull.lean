import ZilberPink.MIProjection
import ZilberPink.MHIndex

/-!
# Full monodromy Lie algebra on a subsystem

If the original generic Lie algebra acts on the matrix
space through monodromy Lie elements, the subsystem's
generic and monodromy Lie algebras agree. No compactness
or connectedness of algebraic monodromy is needed here.
-/

namespace ZilberPink.Coordinates.Variation.Subsystem

open Set EndHodge

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r s : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {hs : M.Smooth} {z : X} {E : IntegralEmbedding (r * r) s}
    (D : (V.based hs z).endomorphisms.Subsystem E) {U : Submodule ℂ (Mat r)} (hE : E.space = subspace U)

include hE

theorem based_map_monodromy_lie_le :
    (lieSpace (V.rational_algebraicMonodromy z)).map E.ad ≤ lieSpace (D.variation.rational_algebraicMonodromy z) := by
  simpa only [based_algebraicMonodromy] using D.map_monodromy_lie_le hE z

theorem based_map_generic_lie :
    (lieSpace (V.rational_genericGroup hs z)).map E.ad = lieSpace (D.variation.rational_genericGroup hs z) := by
  simpa only [based_genericGroup] using D.map_generic_lie hE hs z

theorem full_monodromy_of_image_le
    (h : (lieSpace (V.rational_genericGroup hs z)).map E.ad ≤ (lieSpace (V.rational_algebraicMonodromy z)).map E.ad) :
    lieSpace (D.variation.rational_algebraicMonodromy z) = lieSpace (D.variation.rational_genericGroup hs z) :=
  le_antisymm (D.variation.lie_algebraicMonodromy_le hs z)
    ((D.based_map_generic_lie hE).ge.trans (h.trans (D.based_map_monodromy_lie_le hE)))

theorem full_monodromy_of_commute
    (h : ∀ A ∈ lie (V.genericGroup z), ∃ B ∈ lie (V.algebraicMonodromy z), ∀ T ∈ U, Commute (A - B) T) :
    lieSpace (D.variation.rational_algebraicMonodromy z) = lieSpace (D.variation.rational_genericGroup hs z) := by
  apply D.full_monodromy_of_image_le hE
  rintro _ ⟨A, hA, rfl⟩
  obtain ⟨B, hB, hc⟩ := h A hA
  have he := IntegralEmbedding.ad_eq_zero_of_commute hE hc
  rw [map_sub, sub_eq_zero] at he
  exact ⟨B, hB, he.symm⟩

end ZilberPink.Coordinates.Variation.Subsystem
