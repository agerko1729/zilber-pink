import ZilberPink.MDMonodromy
import ZilberPink.MOSplit

/-!
# The center of the monodromy Lie algebra

The centralizer is taken in the full space of complex
matrices. Its intersection with the monodromy Lie algebra
vanishes when the base satisfies the fixed-part property.
-/

namespace ZilberPink.Coordinates.Variation

open Set EndHodge

variable {X : Type} [TopologicalSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r) (z : X)

noncomputable def monodromyCentralizer : Submodule ℂ (Mat r) where
  carrier := {T | ∀ A ∈ lie (V.algebraicMonodromy z), Commute A T}
  zero_mem' := fun A _ => Commute.zero_right A
  add_mem' := fun hu hv A ha => (hu A ha).add_right (hv A ha)
  smul_mem' := by
    intro c T h A ha
    change A * (c • T) = (c • T) * A
    rw [mul_smul_comm, smul_mul_assoc, (h A ha).eq]

variable [IrreducibleSpace X]

theorem eq_zero_of_central_derived (hs : M.Smooth) {T : Mat r}
    (ht : T ∈ derivedSpan (V.genericGroup z)) (hc : ∀ A ∈ lie (V.genericGroup z), Commute A T) :
    T = 0 := by
  letI := M.pathConnected_points
  obtain ⟨x, _, hm⟩ := (V.group_isGreatest (whole X)).1
  let γ := PathConnectedSpace.somePath (M.point x) (M.point z)
  let B := (V.transportedFrame γ).val
  have he : V.genericGroup z = pointGroup V.weight V.label B :=
    (V.genericGroup_eq_transport hs hm γ).trans
      ((V.transportChange γ).pointGroup_eq (fun _ => (columnSpace_mul _ _ _).symm))
  have hB := V.polarized_transportedFrame γ
  rw [he] at ht hc
  have hg := rational_pointGroup V.weight V.label B hB.basis
  apply hg.eq_zero_of_central_trace hB (torus_le_pointGroup _ _ _) (pointGroup_le_similitudeGroup hB)
    (hg.derivedSpan_le ht)
  · exact fun _ h => hg.commute_of_lie (isConnected_pointGroup _ _ hB.basis).isPreconnected hc h
  exact fun _ E h => E.trace_of_derived h ht

theorem disjoint_monodromyCentralizer (hs : M.Smooth) (h : M.FixedPart) :
    Disjoint (lieSpace (V.rational_algebraicMonodromy z)) (V.monodromyCentralizer z) := by
  obtain ⟨D⟩ := V.exists_monodromySplit hs z h
  apply Submodule.disjoint_def.mpr
  intro T ht hc
  apply V.eq_zero_of_central_derived z hs (V.lie_algebraicMonodromy_le_derivedSpan hs z ht)
  intro A ha
  obtain ⟨B, hb, he⟩ := D.actions_eq A ha
  simpa only [sub_add_cancel] using (he T ht).add_left (hc B hb)

end ZilberPink.Coordinates.Variation
