import ZilberPink.ACLCombined

/-!
# A finite-union criterion in period dimension one

Count the period values of the combined test. Closedness
is required only for their individual fibers. Conversely
the finite-union assertion implies this closedness.
-/

namespace ZilberPink.Coordinates.Variation

open Set

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (hs : M.Smooth) {z : X} {Γ : Subgroup (RationalChange r)}
    (hΓ : V.monodromyGroup z ≤ Γ)
    {Y : Subvariety X} {T : Set (FlagQuotient V.label Γ)}

variable (hp : V.data.p (whole X) = 1) (hn : V.chosenPeriodMap hΓ ⁻¹' T ≠ univ)
include hs hp hn

theorem finite_union_iff_values_one :
    FiniteUnion (V.chosenCombined hΓ T) ↔
      (V.chosenPeriodMap hΓ '' V.combinedPoints hΓ T).Finite ∧
      ∀ x ∈ V.combinedPoints hΓ T, IsClosed (V.chosenPeriodMap hΓ ⁻¹' {V.chosenPeriodMap hΓ x}) := by
  letI := M.noetherian
  let F := V.chosenPeriodMap hΓ
  let U := V.chosenCombined hΓ T
  have hu : locus U = V.combinedPoints hΓ T := V.locus_combined_one hs hΓ hp hn
  have ha (Z) (hZ : Z ∈ U) : ∀ x ∈ (Z : Set X), ∀ y ∈ (Z : Set X), F x = F y :=
    fun _ hx _ hy => V.chosenPeriodMap_constant_on hΓ hs (V.special_flat_of_combined_one hs hΓ hp hn hZ).2 hx hy
  rw [finiteUnion_iff_maximal hs.1,V.maximal_combined_one hs hΓ hp hn]
  constructor
  · intro hf
    constructor
    · rw [← hu]
      simp only [locus,image_iUnion]
      apply hf.biUnion
      intro Z hZ
      apply Set.Subsingleton.finite
      rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
      exact ha Z hZ x hx y hy
    intro x hx
    let B := F ⁻¹' {F x}
    have he : B = locus (U ∩ inside B) := by
      ext y
      constructor
      · intro hy
        have h : y ∈ locus U := hu.symm ▸ V.combinedPoints_of_chosen hΓ hx hy
        obtain ⟨Z,hZ,hyZ⟩ := mem_iUnion₂.mp h
        refine mem_iUnion₂.mpr ⟨Z,⟨hZ,?_⟩,hyZ⟩
        exact fun u huZ => (ha Z hZ u huZ y hyZ).trans hy
      intro hy
      obtain ⟨Z,hZ,hyZ⟩ := mem_iUnion₂.mp hy
      exact hZ.2 hyZ
    change IsClosed B
    rw [he]
    exact (hf.inter_of_left _).isClosed_biUnion (fun Z _ => Z.isClosed)
  rintro ⟨hf,hc⟩
  have ht (b) (hb : b ∈ F '' V.combinedPoints hΓ T) : IsClosed (F ⁻¹' {b}) := by
    obtain ⟨x,hx,rfl⟩ := hb
    exact hc x hx
  apply (hf.biUnion (fun b hb => finite_maximalMembers_inside (ht b hb))).subset
  intro Z hZ
  obtain ⟨x,hx⟩ := Z.isIrreducible.nonempty
  have hm : x ∈ locus U := mem_iUnion₂.mpr ⟨Z,hZ,hx⟩
  have hi : F x ∈ F '' V.combinedPoints hΓ T := mem_image_of_mem _ (hu ▸ hm)
  refine mem_iUnion₂.mpr ⟨F x,hi,V.special_in_chosen_fiber hΓ hs (ht _ hi) ?_⟩
  exact ⟨(V.special_flat_of_combined_one hs hΓ hp hn hZ).1,fun y hy => ha Z hZ y hy x hx⟩

end ZilberPink.Coordinates.Variation
