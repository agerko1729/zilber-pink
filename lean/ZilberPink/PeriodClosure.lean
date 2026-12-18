import ZilberPink.LiftedLowRank
import ZilberPink.SliceClosure

/-!
# The period image and its closure in a polarized quotient

For a torsion-free group of integral isometries the open slice
charts cover the quotient and have holomorphic transitions.
Singularity here means failure of local holomorphic coordinates
with analytic inverse on the closed image set. In particular,
the test looks at the entire germ, without normalizing branches.
-/

namespace ZilberPink.Coordinates.Variation

open Set ComplexGerms PolarizedQuotient
open scoped Matrix.Norms.Elementwise

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n r : ℕ} {M : ProjectiveModel X n} (V : Variation M r)
    {z : X} {Γ : Subgroup (RationalChange r)} (hΓ : V.monodromyGroup z ≤ Γ)

/-- Image inside the topological quotient of polarized flags. -/
def polarizedPeriodImage (Y : Subvariety X) : Set (PolarizedQuotient V.weight V.label (V.Q z) Γ) :=
  forget Γ ⁻¹' (V.chosenPeriodMap hΓ '' (Y : Set X))

/-- Use open slice charts on the polarized quotient. This test
is intended for groups admitting those charts everywhere. -/
def closureSingular : Set (FlagQuotient V.label Γ) :=
  forget Γ '' {y ∈ closure (V.polarizedPeriodImage hΓ (whole X)) |
    ¬ ∃ k, RegularInSlice (closure (V.polarizedPeriodImage hΓ (whole X))) y k}

variable (hQ : ∀ e ∈ Γ, ∀ v u, pairing (V.Q z) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q z) v u)
    (hI : ∀ e ∈ Γ, e.integral) (hfree : ∀ e ∈ Γ, IsOfFinOrder e → e = 1)

include hQ hI hfree in
/-- A regular germ of the actual image is already locally
closed. Its closure cannot create a singularity there. -/
theorem closureSingular_preimage_subset :
    V.chosenPeriodMap hΓ ⁻¹' V.closureSingular hΓ ⊆ V.chosenPeriodMap hΓ ⁻¹' V.liftedSingular hΓ := by
  rintro x ⟨y, ⟨_, hbad⟩, he⟩
  obtain ⟨C, rfl⟩ := Quotient.exists_rep y
  let D : InvertibleFrame r := ⟨C.val, C.property.1⟩
  have hD : V.chosenPeriodMap hΓ x = flagClass V.label Γ D := he.symm
  apply (V.mem_liftedSingular_iff hΓ hD).mpr
  rintro ⟨k, hk⟩
  have ht := (V.regularInSlice_chosenPeriodMap_iff hΓ hQ hI hfree C (whole X) k).mpr hk
  exact hbad ⟨k, ht.closure⟩

include hQ hI hfree in
theorem closureSingular_preimage_empty_of_lifted (h : V.liftedSingular hΓ = ∅) :
    V.chosenPeriodMap hΓ ⁻¹' V.closureSingular hΓ = ∅ := by
  apply subset_empty_iff.mp
  simpa only [h, preimage_empty] using V.closureSingular_preimage_subset hΓ hQ hI hfree

/-- If no period lies in the test set and there are no numerical
exceptions, neither class has a member, even of period rank zero. -/
theorem chosen_empty_of_tests (hs : M.Smooth) {T : Set (FlagQuotient V.label Γ)}
    (he : V.chosenPeriodMap hΓ ⁻¹' T = ∅) (hn : V.imageNumerical z = ∅) :
    V.chosenImageNumerical hΓ = ∅ ∧ V.chosenCombined hΓ T = ∅ ∧ V.ChosenConclusion hΓ T := by
  have hn' := (V.chosenImageNumerical_eq hΓ).trans hn
  refine ⟨hn', ?_, (V.chosenConclusion_iff hΓ hs).mpr ?_⟩
  · apply eq_empty_of_forall_notMem
    rintro Z (hz | ⟨_, hi⟩)
    · rw [hn'] at hz
      exact hz
    obtain ⟨x, hx⟩ := Z.isIrreducible.nonempty
    have ht : x ∈ V.chosenPeriodMap hΓ ⁻¹' T := hi ⟨x, hx, rfl⟩
    rw [he] at ht
    exact ht
  · rw [he]
    exact ⟨V.imageConclusion_of_numerical_empty hs hn (Or.inl finite_empty), empty_ne_univ⟩

include hQ hI hfree in
/-- Both atypical classes are empty in lattice rank at most three. -/
theorem closureConclusion_low_rank (hs : M.Smooth) (hr : r ≤ 3) :
    V.chosenImageNumerical hΓ = ∅ ∧ V.chosenCombined hΓ (V.closureSingular hΓ) = ∅ ∧
      V.ChosenConclusion hΓ (V.closureSingular hΓ) :=
  V.chosen_empty_of_tests hΓ hs (V.closureSingular_preimage_empty_of_lifted hΓ hQ hI hfree
    (V.liftedSingular_empty_low_rank hΓ hQ hI hs hr)) (V.imageNumerical_empty_low_rank hs hr z)

theorem imageNumerical_empty_of_period_zero (hs : M.Smooth) (hp : V.data.p (whole X) = 0)
    (z : X) : V.imageNumerical z = ∅ := by
  rw [V.imageNumerical_eq_smooth hs]
  apply eq_empty_of_forall_notMem
  rintro Y ⟨hy, hl⟩
  change V.data.δ Y < V.data.δ (whole X) at hl
  have h := V.period_lt_of_special_smooth hs hy (fun he => lt_irrefl _ (he ▸ hl))
  have hn : 0 ≤ V.data.p Y := Int.natCast_nonneg _
  omega

include hQ hI hfree in
theorem closureConclusion_period_zero (hs : M.Smooth) (hp : V.data.p (whole X) = 0) :
    V.chosenImageNumerical hΓ = ∅ ∧ V.chosenCombined hΓ (V.closureSingular hΓ) = ∅ ∧
      V.ChosenConclusion hΓ (V.closureSingular hΓ) :=
  V.chosen_empty_of_tests hΓ hs (V.closureSingular_preimage_empty_of_lifted hΓ hQ hI hfree
    (V.liftedSingular_empty_period_zero hΓ hQ hI hs hp)) (V.imageNumerical_empty_of_period_zero hs hp z)

end ZilberPink.Coordinates.Variation