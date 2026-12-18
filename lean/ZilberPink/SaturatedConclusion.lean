import ZilberPink.ChosenConclusion
import ZilberPink.OrbitSpread
import ZilberPink.SaturatedPeriod
import ZilberPink.SingularFlat
import ZilberPink.SmoothNumerical

/-!
# Finiteness on proper closed preimages of period tests

In period rank at most one, each component of such a preimage
has period rank zero. Any special subvariety it contains equals
the component. Thus only numerical finiteness remains.
-/

namespace ZilberPink.Coordinates.Variation

open Set

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r) {A : Set X}

/-- A proper special subvariety has smaller period rank. -/
theorem period_lt_of_special_smooth (hs : M.Smooth) {Y : Subvariety X}
    (hY : Y ∈ V.data.special) (hn : Y ≠ whole X) : V.data.p Y < V.data.p (whole X) := by
  refine lt_of_le_of_ne (V.period_mono (le_whole Y)) fun h => ?_
  exact hY (whole X) (lt_of_le_of_ne (le_whole Y) hn) (V.group_eq_of_full_period hs h).symm

/-- The orbit spread bound suffices for emptiness even when
algebraicity of transported loci is unknown. -/
theorem imageNumerical_empty_of_spread (hs : M.Smooth) (h : V.OrbitSpreadLE univ 1)
    (z : X) : V.imageNumerical z = ∅ := by
  rw [V.imageNumerical_eq_smooth hs]
  apply subset_empty_iff.mp
  rintro Y ⟨hY, hd⟩
  change V.data.a Y - V.data.p Y < V.data.a (whole X) - V.data.p (whole X) at hd
  have hp := V.period_lt_of_special_smooth hs hY (fun he => lt_irrefl _ (he ▸ hd))
  have ha := V.orbit_gap_le_of_componentSpread h.components (subset_univ _) (le_whole Y)
  omega

theorem special_in_flat_components (hs : M.Smooth) (hA : IsClosed A)
    (h : ∀ Y ∈ maximalMembers (inside A), V.data.p Y = 0) :
    V.data.special ∩ inside A ⊆ maximalMembers (inside A) := by
  letI := M.noetherian
  rintro Z ⟨hz, hZ⟩
  obtain ⟨Y, hy, hle⟩ := exists_maximal_inside hA hZ
  rcases eq_or_lt_of_le hle with he | hlt
  · exact he.symm ▸ hy
  · exact (hz Y hlt (V.group_eq_of_period_zero_smooth hs (h Y hy) hle).symm).elim

theorem conclusion_iff_numerical_of_flat_components (hs : M.Smooth) (hA : IsClosed A)
    (h : ∀ Y ∈ maximalMembers (inside A), V.data.p Y = 0) :
    LocusConclusion V.data A ↔ FiniteLocus V.data.numerical := by
  letI := M.noetherian
  refine ⟨And.left, fun hnum => ⟨hnum, finiteLocus_of_finite_max hs.1 _ ?_⟩⟩
  apply (hnum.1.union (finite_maximalMembers_inside hA)).subset
  rintro Z ⟨hz | hz, hm⟩
  · exact Or.inl ⟨hz, fun Y hy => hm Y (Or.inl hy)⟩
  · exact Or.inr (V.special_in_flat_components hs hA h hz)

variable {z : X} {Γ : Subgroup (RationalChange r)} (hΓ : V.monodromyGroup z ≤ Γ)
    {T : Set (FlagQuotient V.label Γ)}

theorem chosenConclusion_iff_numerical_of_period_le_one (hs : M.Smooth)
    (hp : V.data.p (whole X) ≤ 1) (hA : IsClosed (V.chosenPeriodMap hΓ ⁻¹' T))
    (hn : V.chosenPeriodMap hΓ ⁻¹' T ≠ univ) :
    V.ChosenConclusion hΓ T ↔ FiniteLocus (V.chosenImageNumerical hΓ) := by
  rw [V.chosenConclusion_iff hΓ hs, and_iff_left hn, V.imageLocusConclusion_iff_smooth hs,
      V.chosenImageNumerical_eq, V.imageNumerical_eq_smooth hs]
  apply V.conclusion_iff_numerical_of_flat_components hs hA
  intro Y hY
  have hl := V.period_lt_of_chosen_preimage hΓ hs hA hn hY.1
  have hn' : 0 ≤ V.data.p Y := Int.natCast_nonneg _
  omega

theorem chosenConclusion_of_period_and_spread (hs : M.Smooth)
    (hp : V.data.p (whole X) ≤ 1) (ha : V.OrbitSpreadLE univ 1)
    (hA : IsClosed (V.chosenPeriodMap hΓ ⁻¹' T)) (hn : V.chosenPeriodMap hΓ ⁻¹' T ≠ univ) :
    V.ChosenConclusion hΓ T := by
  apply (V.chosenConclusion_iff_numerical_of_period_le_one hΓ hs hp hA hn).mpr
  rw [V.chosenImageNumerical_eq, V.imageNumerical_empty_of_spread hs ha]
  exact finiteLocus_of_finite_max hs.1 _ (finite_empty.subset fun _ h => h.1)

theorem chosenConclusion_domain_le_one (hs : M.Smooth) (ha : V.data.a (whole X) ≤ 1)
    (hA : IsClosed (V.chosenPeriodMap hΓ ⁻¹' T)) (hn : V.chosenPeriodMap hΓ ⁻¹' T ≠ univ) :
    V.ChosenConclusion hΓ T :=
  V.chosenConclusion_of_period_and_spread hΓ hs
    ((V.period_le_domain _).trans ha) (V.orbitSpreadLE_of_domain_le ha) hA hn

/-- No compactness, dimension or algebraicity premise on Hodge loci. -/
theorem chosenConclusion_low_rank (hs : M.Smooth) (hr : r ≤ 3)
    (hA : IsClosed (V.chosenPeriodMap hΓ ⁻¹' T)) (hn : V.chosenPeriodMap hΓ ⁻¹' T ≠ univ) :
    V.ChosenConclusion hΓ T :=
  V.chosenConclusion_domain_le_one hΓ hs (V.domain_le_one_low_rank hr _) hA hn

end ZilberPink.Coordinates.Variation