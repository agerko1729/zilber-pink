import ZilberPink.ChosenQuotient
import ZilberPink.ComparisonInputs
import ZilberPink.SmoothCurves

/-!
# Finiteness with a prescribed subset of the chosen quotient

The second test asks whether the whole period image of a special
subvariety lies in a given subset. A proper preimage ensures that
both finite unions are proper. The subset is an input. In particular
this argument does not construct a reduced analytic image or its
singular locus.
-/

namespace ZilberPink

open Set

/-- A finite union of proper closed subvarieties cannot cover
an irreducible base. -/
theorem FiniteLocus.ne_univ {X : Type*} [TopologicalSpace X] [IrreducibleSpace X]
    {U : Set (Subvariety X)} (h : FiniteLocus U) (hn : whole X ∉ U) : locus U ≠ univ := by
  classical
  intro he
  let S := (fun Z : Subvariety X => (Z : Set X)) '' maximalMembers U
  have hs : S.Finite := h.1.image _
  have hc : ∀ C ∈ hs.toFinset, IsClosed C := by
    intro C hC
    obtain ⟨Z, _, rfl⟩ := hs.mem_toFinset.mp hC
    exact Z.isClosed
  have hsub : (whole X : Set X) ⊆ ⋃₀ (hs.toFinset : Set (Set X)) := by
    rw [hs.coe_toFinset]
    intro x _
    have hx : x ∈ locus (maximalMembers U) := by rw [← h.2.1, he]; exact mem_univ _
    obtain ⟨Z, hZ, hxZ⟩ := mem_iUnion₂.mp hx
    exact ⟨Z, ⟨Z, hZ, rfl⟩, hxZ⟩
  obtain ⟨C, hC, hle⟩ := isIrreducible_iff_sUnion_isClosed.mp (whole X).isIrreducible hs.toFinset hc hsub
  obtain ⟨Z, hZ, rfl⟩ := hs.mem_toFinset.mp hC
  have heq : Z = whole X := le_antisymm (le_whole Z) hle
  exact hn (heq ▸ hZ.1)

namespace Coordinates.Variation

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r) {z : X}
    {Γ : Subgroup (RationalChange r)} (hΓ : V.monodromyGroup z ≤ Γ)

/-- Include special subvarieties whose entire image lies in the
prescribed set, even without a strict numerical defect drop. -/
def chosenCombined (T : Set (FlagQuotient V.label Γ)) : Set (Subvariety X) :=
  V.chosenImageNumerical hΓ ∪
    {Z | Z ∈ V.pathSpecial ∧ V.chosenPeriodMap hΓ '' (Z : Set X) ⊆ T}

/-- Finitely many maximal members covering each locus, with
both unions Zariski closed and proper. -/
def ChosenConclusion (T : Set (FlagQuotient V.label Γ)) : Prop :=
  (FiniteLocus (V.chosenImageNumerical hΓ) ∧ locus (V.chosenImageNumerical hΓ) ≠ univ) ∧
    (FiniteLocus (V.chosenCombined hΓ T) ∧ locus (V.chosenCombined hΓ T) ≠ univ)

variable (hs : M.Smooth) {T : Set (FlagQuotient V.label Γ)}

include hs in
theorem chosenConclusion_iff :
    V.ChosenConclusion hΓ T ↔ V.ImageLocusConclusion z (V.chosenPeriodMap hΓ ⁻¹' T) ∧
      V.chosenPeriodMap hΓ ⁻¹' T ≠ univ := by
  rw [← V.chosenImageLocusConclusion_iff hΓ, V.chosenImageLocusConclusion_preimage_iff]
  constructor
  · rintro ⟨⟨hn, _⟩, hc, hproper⟩
    refine ⟨⟨hn, hc⟩, fun he => ?_⟩
    have hw : whole X ∈ V.chosenCombined hΓ T := by
      right
      refine ⟨fun Y hY => (not_lt_of_ge (le_whole Y) hY).elim, image_subset_iff.mpr ?_⟩
      rw [he]
      exact subset_univ _
    exact hproper (eq_univ_of_forall fun x => mem_iUnion₂.mpr ⟨whole X, hw, mem_univ x⟩)
  · rintro ⟨⟨hn, hc⟩, hproper⟩
    have hw : whole X ∉ V.chosenImageNumerical hΓ := by
      rw [V.chosenImageNumerical_eq hΓ, V.imageNumerical_eq_smooth hs z]
      exact fun h => lt_irrefl _ h.2
    refine ⟨⟨hn, hn.ne_univ hw⟩, hc, hc.ne_univ ?_⟩
    rintro (h | ⟨_, h⟩)
    · exact hw h
    · exact hproper (eq_univ_of_forall fun x => h ⟨x, mem_univ x, rfl⟩)

include hs in
/-- Given both optimality bounds, the preimage need only be proper. -/
theorem chosenConclusion_of_finite_optima (ht : V.ClosedTransported)
    (hn : V.chosenPeriodMap hΓ ⁻¹' T ≠ univ)
    (hS : (optima V.data.e univ).Finite)
    (hA : (optima V.data.e (inside (V.chosenPeriodMap hΓ ⁻¹' T))).Finite) :
    V.ChosenConclusion hΓ T :=
  (V.chosenConclusion_iff hΓ hs).mpr ⟨V.imageConclusion_of_finite_optima hs ht z _ hS hA, hn⟩

include hs in
theorem chosenConclusion_of_closed_and_families (ht : V.ClosedTransported)
    (hf : ∀ Y : Subvariety X, Nonempty (ComparisonFamily V (Y : Set X)))
    (hA : IsClosed (V.chosenPeriodMap hΓ ⁻¹' T)) (hn : V.chosenPeriodMap hΓ ⁻¹' T ≠ univ) :
    V.ChosenConclusion hΓ T :=
  (V.chosenConclusion_iff hΓ hs).mpr ⟨(V.imageLocusConclusion_iff_smooth hs z _).mpr
    (V.conclusion_of_closed_and_families hs ht hf hA), hn⟩

include hs in
theorem chosenConclusion_of_factorization (ht : V.ClosedTransported)
    (hf : ∀ Z : Subvariety X, Nonempty (ComparisonFamily V (Z : Set X)))
    {Y : Type*} [TopologicalSpace Y] {f : X → Y} {ι : Y → FlagQuotient V.label Γ}
    (he : V.chosenPeriodMap hΓ = ι ∘ f) (hi : Function.Injective ι)
    (hc : Continuous f) (hd : DenseRange f) {T' : Set Y} (hT : IsClosed T') (hne : T' ≠ univ) :
    V.ChosenConclusion hΓ (ι '' T') := by
  obtain ⟨hA, hn⟩ := V.chosenPeriodMap_closed_preimage hΓ he hi hc hd hT hne
  exact V.chosenConclusion_of_closed_and_families hΓ hs ht hf hA hn

include hs in
/-- For rank at most three on a smooth curve no arithmetic
comparison or algebraicity of transported loci is needed. -/
theorem chosenConclusion_curve_low_rank (hd : sdim (whole X) ≤ 1) (hr : r ≤ 3)
    (hA : IsClosed (V.chosenPeriodMap hΓ ⁻¹' T)) (hn : V.chosenPeriodMap hΓ ⁻¹' T ≠ univ) :
    V.ChosenConclusion hΓ T :=
  (V.chosenConclusion_iff hΓ hs).mpr ⟨V.imageConclusion_curve_low_rank_smooth hs hd hr z hA, hn⟩

end Coordinates.Variation
end ZilberPink
