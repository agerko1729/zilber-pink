import ZilberPink.MONormalPoint
import ZilberPink.MOChange
import ZilberPink.MHIndex
import ZilberPink.AVAdjoint

/-!
# Normalization and the monodromy Lie algebra

The full Zariski closure of the loop group is normalized by
the generic Mumford--Tate group. Inclusion in the latter is
only asserted here at the Lie algebra level.
-/

namespace ZilberPink.Coordinates.Variation

open Set EndHodge

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r) (hs : M.Smooth) (z : X)

def NormalMonodromy : Prop := V.genericGroup z ⊆ groupNormalizer (V.algebraicMonodromy z)

theorem normalMonodromy_of_fixedPart (h : M.FixedPart) : V.NormalMonodromy z :=
  V.generic_normalizes_of_point (V.point_normalizes_monodromy h)

include hs in
theorem normalMonodromy_compact (hk : M.ClassicallyCompact) : V.NormalMonodromy z :=
  V.normalMonodromy_of_fixedPart z (M.fixedPart_compact hs hk)

omit [IrreducibleSpace X] in
theorem monodromy_bracket_mem (h : V.NormalMonodromy z) {A T : Mat r}
    (ha : A ∈ lie (V.genericGroup z)) (ht : T ∈ lie (V.algebraicMonodromy z)) :
    A * T - T * A ∈ lie (V.algebraicMonodromy z) :=
  (V.rational_algebraicMonodromy z).bracket_mem_of_normalizes h ha ht

noncomputable def monodromySpace : Submodule ℂ (Vec (r * r)) :=
  lieSubspace (V.rational_algebraicMonodromy z)

theorem monodromySpace_le : V.monodromySpace z ≤ lieSubspace (V.rational_genericGroup hs z) :=
  fun _ hv => V.lie_algebraicMonodromy_le hs z hv

theorem exists_monodromySubsystem (h : V.NormalMonodromy z) :
    ∃ (s : ℕ) (E : IntegralEmbedding (r * r) s), E.space = V.monodromySpace z ∧
      Nonempty ((V.based hs z).endomorphisms.Subsystem E) := by
  let H := V.rational_algebraicMonodromy z
  apply V.exists_matrixSubsystem hs z (lieSpace H)
  · exact fun σ _ hv => H.map_mem_lie σ hv
  · exact fun _ ht => (H.groupNormalizer_le (h ht)).2
  · rintro _ ⟨γ, rfl⟩
    exact (V.transportChange γ).maps_lie (V.transport_maps_algebraicMonodromy γ)

end ZilberPink.Coordinates.Variation
