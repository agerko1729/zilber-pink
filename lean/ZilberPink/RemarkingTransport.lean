import ZilberPink.ConjugateGroup
import ZilberPink.LatticeRemarking
import ZilberPink.PartialTransport

/-!
# Path transport in the new lattice

Compare both path lifts at every time using the overlap
identities. The resulting map of the initial rational fibers
is locally constant along the interval.
-/

namespace ZilberPink.Coordinates.Variation.ReferenceLattice

open Filter Set unitInterval
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
  {V : Variation M r} {x y z : X} (D : V.ReferenceLattice z) (hs : M.Smooth)

theorem transportChange (γ : Path (M.point x) (M.point y)) :
    (D.variation hs).transportChange γ = D.marking y * V.transportChange γ * (D.marking x)⁻¹ := by
  let W := D.variation hs
  let P := fun t : I => M.value (γ t)
  let K := fun t : I => (W.transportAlong γ t)⁻¹ * D.marking (P t) * V.transportAlong γ t
  have hc : IsLocallyConstant K := by
    refine (IsLocallyConstant.iff_eventually_eq K).mpr fun t => ?_
    filter_upwards [V.transportAlong_near γ t, W.transportAlong_near γ t] with u hv hw
    obtain ⟨hv, he⟩ := hv
    obtain ⟨hw, hf⟩ := hw
    let A := V.transition hv (V.covers (P u))
    have he' : A * V.transportAlong γ u = V.transportAlong γ t := he
    have hf' : (D.marking (P t) * A * (D.marking (P u))⁻¹) * W.transportAlong γ u =
        W.transportAlong γ t := by
      rw [D.transition_eq hs hw (W.covers _)] at hf
      exact hf
    unfold K
    rw [← he', ← hf']
    simp only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]
  have h₀ : RationalChange.ofLattice (LinearEquiv.refl ℤ (Fin r → ℤ)) = 1 := by
    apply RationalChange.eq_of_left_eq
    simp [RationalChange.ofLattice, LinearMap.toMatrix'_id]
  have he : (W.transportChange γ)⁻¹ * D.marking y * V.transportChange γ = D.marking x := by
    simpa only [K, P, transportAlong_zero, transportAlong_one, h₀, inv_one, one_mul, mul_one,
      Path.source, Path.target, ProjectiveModel.value_point] using hc.apply_eq_of_preconnectedSpace 1 0
  apply eq_mul_inv_iff_mul_eq.mpr
  rw [← he, mul_assoc, mul_inv_cancel_left]

theorem transportedFrame (γ : Path (M.point x) (M.point z)) :
    ((D.variation hs).transportedFrame γ).val = D.e.l * (V.transportedFrame γ).val := by
  change ((D.variation hs).transportChange γ).l * ((D.marking x).l * V.H x x) =
    D.e.l * ((V.transportChange γ).l * V.H x x)
  rw [D.transportChange hs, D.marking_self, ← mul_assoc, ← RationalChange.mul_l, inv_mul_cancel_right,
    RationalChange.mul_l, mul_assoc]

theorem monodromyGroup_eq : (D.variation hs).monodromyGroup z = D.e.conjugateGroup (V.monodromyGroup z) := by
  apply le_antisymm
  · rintro _ ⟨γ, rfl⟩
    rw [D.transportChange hs γ, D.marking_self, D.e.conj_mem_conjugateGroup]
    exact ⟨γ, rfl⟩
  · rintro _ ⟨t, ⟨γ, rfl⟩, rfl⟩
    refine ⟨γ, ?_⟩
    change (D.variation hs).transportChange γ = D.e * V.transportChange γ * D.e⁻¹
    rw [D.transportChange hs γ, D.marking_self]

theorem monodromyGroup_le {Γ : Subgroup (RationalChange r)} (hΓ : V.monodromyGroup z ≤ Γ) :
    (D.variation hs).monodromyGroup z ≤ D.e.conjugateGroup Γ := by
  rw [D.monodromyGroup_eq hs]
  exact D.e.conjugateGroup_mono hΓ

end ZilberPink.Coordinates.Variation.ReferenceLattice
