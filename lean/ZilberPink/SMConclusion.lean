import ZilberPink.SMSmall
import ZilberPink.SMCentralizer

/-!
# Empty atypical classes for a monodromy splitting with small moving orbit

The level preserves the generic group and the monodromy Lie
algebra. The image need not be closed. The singularity test
uses the closure but only attained period values enter the
second class.
-/

namespace ZilberPink.Coordinates.Variation.MonodromySplit

open Set

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n r : ℕ} {M : ProjectiveModel X n} {V : Variation M r} {hs : M.Smooth} {z : X}
    (D : V.MonodromySplit hs z) {Γ : Subgroup (RationalChange r)} (hΓ : V.monodromyGroup z ≤ Γ)
    (hQ : ∀ e ∈ Γ, ∀ v u, pairing (V.Q z) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q z) v u)
    (hI : ∀ e ∈ Γ, e.integral) (hN : ∀ e ∈ Γ, MapsTo e.act (V.genericGroup z) (V.genericGroup z))
    (hM : ∀ e ∈ Γ, MapsTo e.act (lie (V.algebraicMonodromy z)) (lie (V.algebraicMonodromy z)))

theorem increment_le_moving (Y : Subvariety X) :
    V.data.a Y - D.fixed.variation.data.a Y ≤ D.moving.variation.data.a Y := by
  rw [← D.orbit]
  exact sub_le_iff_le_add.mpr (D.moving.variation.directSum_domain_le D.fixed.variation rfl Y)

include hQ hI hN hM in
theorem hodgeSingular_preimage_empty (ha : D.moving.variation.data.a (whole X) ≤ 1) :
    V.chosenPeriodMap hΓ ⁻¹' V.hodgeSingular hΓ = ∅ :=
  D.fixed.hodgeSingular_preimage_empty_of_increment hΓ hQ hI hN (D.preserves_fixed hN hM) D.zero
    ((D.increment_le_moving _).trans ha)

include hQ hI hN hM in
theorem hodgeConclusion (ha : D.moving.variation.data.a (whole X) ≤ 1) :
    V.chosenImageNumerical hΓ = ∅ ∧ V.chosenCombined hΓ (V.hodgeSingular hΓ) = ∅ ∧
      V.ChosenConclusion hΓ (V.hodgeSingular hΓ) :=
  V.chosen_empty_of_tests hΓ hs (D.hodgeSingular_preimage_empty hΓ hQ hI hN hM ha)
    (V.imageNumerical_empty_of_spread hs (D.spread ha) z)

theorem hodgeConclusion_monodromy (ha : D.moving.variation.data.a (whole X) ≤ 1) :
    let hΓ : V.monodromyGroup z ≤ V.monodromyGroup z := le_rfl
    V.chosenImageNumerical hΓ = ∅ ∧ V.chosenCombined hΓ (V.hodgeSingular hΓ) = ∅ ∧
      V.ChosenConclusion hΓ (V.hodgeSingular hΓ) := by
  refine D.hodgeConclusion le_rfl ?_ ?_ (V.monodromy_maps_genericGroup z) ?_ ha
  · rintro _ ⟨γ, rfl⟩
    exact V.transportChange_isometry γ
  · rintro _ ⟨γ, rfl⟩
    exact V.transportChange_integral γ
  rintro _ ⟨γ, rfl⟩
  exact (V.transportChange γ).maps_lie (V.transport_maps_algebraicMonodromy γ)

end ZilberPink.Coordinates.Variation.MonodromySplit
