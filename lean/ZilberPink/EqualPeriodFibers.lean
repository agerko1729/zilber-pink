import ZilberPink.EqualPeriodRelation
import ZilberPink.EqualPeriodBounds

/-!
# Uniform bounds on the algebraic fibers of a period curve

Treat regular inverse images of every fiber simultaneously.
The component section bound in particular applies to finite,
disjoint linear sections, using degree one. All counts
concern distinct points or components.
-/

namespace ZilberPink.Coordinates.Variation

open Set

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n d : ℕ} {M : ProjectiveModel X n}
    (V : Variation M d) (hs : M.Smooth) {x : X} {Γ : Subgroup (RationalChange d)}
    (hΓ : V.monodromyGroup x ≤ Γ) (hl : V.DomainLevel hs x Γ) (hp : V.data.p (whole X) ≤ 1)
    {T : Type} [TopologicalSpace T] {m : ℕ} {N : ProjectiveModel T m}
    {f : T → X} (hf : N.RegularInCharts M f)

include hs hl hp hf

theorem degreeCut_period_fibers_one :
    ∃ b, ∀ y, N.DegreeCut b ((V.chosenPeriodMap hΓ ∘ f) ⁻¹' {y}) := by
  obtain ⟨b,hb⟩ := M.degreeCut_fibers N
    (V.isClosed_equal_period_one hs hΓ hl (M.regular_fst N) (hf.comp (M.regular_snd N)) hp)
  refine ⟨b,fun y => ?_⟩
  by_cases he : y ∈ range (V.chosenPeriodMap hΓ)
  · obtain ⟨z,rfl⟩ := he
    have h : (V.chosenPeriodMap hΓ ∘ f) ⁻¹' {V.chosenPeriodMap hΓ z} =
        {t | V.chosenPeriodMap hΓ z = V.chosenPeriodMap hΓ (f t)} := Set.ext fun _ => eq_comm
    rw [h]
    exact hb z
  rw [show (V.chosenPeriodMap hΓ ∘ f) ⁻¹' {y} = ∅ from subset_empty_iff.mp fun t ht => (he ⟨f t,ht⟩).elim]
  exact N.degreeCut_empty b

variable [IrreducibleSpace T]

theorem bound_period_fibers_one :
    ∃ B, ∀ y, let S := (V.chosenPeriodMap hΓ ∘ f) ⁻¹' {y}
      (maximalMembers (inside S)).Finite ∧ (maximalMembers (inside S)).ncard ≤ B ∧
        (S.Finite → S.ncard ≤ B) := by
  obtain ⟨b,hb⟩ := V.degreeCut_period_fibers_one hs hΓ hl hp hf
  obtain ⟨B,hB⟩ := N.bound_degreeCut b
  refine ⟨B,fun y => ?_⟩
  obtain ⟨hfin,hle⟩ := hB _ (hb y)
  exact ⟨hfin,hle,fun h =>
    (N.ncard_le_components_of_finite_at (hb y).isClosed Subset.rfl (fun _ _ _ hY _ => h.subset hY)).2.trans hle⟩

theorem bound_period_component_sections_one (c : ℕ) :
    ∃ B, ∀ y, let S := (V.chosenPeriodMap hΓ ∘ f) ⁻¹' {y}
      ∀ L : Set T, N.DegreeCut c L → ∀ Z ∈ maximalMembers (inside S), ((Z : Set T) ∩ L).Finite →
        {t ∈ (Z : Set T) ∩ L | ∀ Y ∈ maximalMembers (inside S), t ∈ (Y : Set T) → Y = Z}.ncard ≤ B := by
  obtain ⟨b,hb⟩ := V.degreeCut_period_fibers_one hs hΓ hl hp hf
  obtain ⟨B,hB⟩ := N.bound_sections_degreeCut b c
  exact ⟨B,fun y L => hB _ L (hb y)⟩

end ZilberPink.Coordinates.Variation
