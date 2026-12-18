import ZilberPink.OrbitSpread
import ZilberPink.ChosenConclusion

/-!
# The irreducible inputs requiring a comparison family

For a fixed test on a smooth base this is a finite list. It
includes only the base and input components admitting a point
whose orbit dimension drops by at least two from their maximum.
-/

namespace ZilberPink.Coordinates

open Set

namespace Variation

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r) {A : Set X}

def comparisonLoci (A : Set X) : Set (Subvariety X) :=
  {Y ∈ insert (whole X) (maximalMembers (inside A)) |
    ∃ x ∈ (Y : Set X), V.pointOrbitRank x + 2 ≤ V.data.a Y}

theorem finite_comparisonLoci (hA : IsClosed A) : (V.comparisonLoci A).Finite := by
  letI := M.noetherian
  exact ((finite_maximalMembers_inside hA).insert (whole X)).subset fun _ h => h.1

/-- No smoothness, bounded-class theorem or period quotient is
needed for this part of the reduction. -/
theorem finite_both_optima_of_comparisonLoci (hA : IsClosed A)
    (hf : ∀ Y ∈ V.comparisonLoci A, Nonempty (ComparisonFamily V (Y : Set X))) :
    (optima V.data.e univ).Finite ∧ (optima V.data.e (inside A)).Finite := by
  letI := M.noetherian
  have h (Y : Subvariety X) (hy : Y ∈ insert (whole X) (maximalMembers (inside A))) :
      (optima V.data.e (inside (Y : Set X))).Finite := by
    by_cases hd : ∃ x ∈ (Y : Set X), V.pointOrbitRank x + 2 ≤ V.data.a Y
    · obtain ⟨F⟩ := hf Y ⟨hy, hd⟩
      obtain ⟨R⟩ := ComparisonFamily.ambient V Y.isClosed F
      exact R.finite
    have he : V.OrbitSpreadLE (Y : Set X) 1 := (V.orbitSpreadLE_iff Y).mpr (by
      intro x hx
      have hn : ¬ V.pointOrbitRank x + 2 ≤ V.data.a Y := fun ht => hd ⟨x, hx, ht⟩
      omega)
    exact V.finite_optima_of_componentOrbitSpread he.components Y.isClosed
  have hu : inside ((whole X) : Set X) = univ := eq_univ_of_forall le_whole
  refine ⟨hu ▸ h (whole X) (mem_insert _ _), ?_⟩
  refine ((finite_maximalMembers_inside hA).biUnion
    (fun Y hY => h Y (mem_insert_of_mem _ hY))).subset ?_
  intro Z hz
  obtain ⟨Y, hy, hzy⟩ := exists_maximal_inside (Z := Z) hA hz.1
  exact mem_iUnion₂.mpr ⟨Y, hy, hzy, fun W hw hlt => hz.2 W (fun _ hx => hy.1 (hw hx)) hlt⟩

theorem imageConclusion_of_comparisonLoci (hs : M.Smooth) (ht : V.ClosedTransported)
    (z : X) (hA : IsClosed A)
    (hf : ∀ Y ∈ V.comparisonLoci A, Nonempty (ComparisonFamily V (Y : Set X))) :
    V.ImageLocusConclusion z A := by
  obtain ⟨hS, hA'⟩ := V.finite_both_optima_of_comparisonLoci hA hf
  exact V.imageConclusion_of_finite_optima hs ht z A hS hA'

theorem chosenConclusion_of_comparisonLoci {z : X} {Γ : Subgroup (RationalChange r)}
    (hΓ : V.monodromyGroup z ≤ Γ) (hs : M.Smooth) (ht : V.ClosedTransported)
    {T : Set (FlagQuotient V.label Γ)} (hA : IsClosed (V.chosenPeriodMap hΓ ⁻¹' T))
    (hn : V.chosenPeriodMap hΓ ⁻¹' T ≠ univ)
    (hf : ∀ Y ∈ V.comparisonLoci (V.chosenPeriodMap hΓ ⁻¹' T), Nonempty (ComparisonFamily V (Y : Set X))) :
    V.ChosenConclusion hΓ T :=
  (V.chosenConclusion_iff hΓ hs).mpr ⟨V.imageConclusion_of_comparisonLoci hs ht z hA hf, hn⟩

end Variation

/-- Conditional on algebraicity of transported containment loci
and existence of families on inputs with large orbit drops. -/
theorem strongFiniteness_of_restrictedFamilies
    (h : ∀ (X : Type) [TopologicalSpace X] [IrreducibleSpace X] (n : ℕ) (M : ProjectiveModel X n),
      M.Smooth → ∀ (r : ℕ) (V : Variation M r), V.ClosedTransported ∧
        ∀ Y : Subvariety X, (∃ x ∈ (Y : Set X), V.pointOrbitRank x + 2 ≤ V.data.a Y) →
          Nonempty (ComparisonFamily V (Y : Set X))) :
    StrongFiniteness := by
  intro X _ _ n M hs r V A hA
  obtain ⟨ht, hf⟩ := h X n M hs r V
  obtain ⟨hS, hA'⟩ := V.finite_both_optima_of_comparisonLoci hA (fun Y hY => hf Y hY.2)
  exact conclusion_of_two_inputs V hs (V.geometry_of_closed hs ht) A hS hA'

end ZilberPink.Coordinates
