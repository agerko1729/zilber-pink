import ZilberPink.ACLSpecial

/-!
# Which special subvarieties lie over singular periods?

For a proper preimage in period dimension one, the extra
points are exactly those mapping into it whose group
dimension falls. Both tests are constant on period fibers.
-/

namespace ZilberPink.Coordinates.Variation

open Set

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (hs : M.Smooth) {z : X} {Γ : Subgroup (RationalChange r)}
    (hΓ : V.monodromyGroup z ≤ Γ)
    {Y : Subvariety X} {T : Set (FlagQuotient V.label Γ)}

def combinedPoints (T : Set (FlagQuotient V.label Γ)) : Set X :=
  V.exceptionalPoints ∪ (V.groupDrop ∩ V.chosenPeriodMap hΓ ⁻¹' T)

theorem combinedPoints_of_chosen {x y : X} (hy : y ∈ V.combinedPoints hΓ T)
    (he : V.chosenPeriodMap hΓ x = V.chosenPeriodMap hΓ y) : x ∈ V.combinedPoints hΓ T := by
  rcases hy with h | ⟨h,ht⟩
  · left
    change V.pointOrbitRank x + 2 ≤ _
    rw [V.pointOrbitRank_eq_of_chosen hΓ he]
    exact h
  exact Or.inr ⟨V.groupDrop_of_chosen hΓ h he,show V.chosenPeriodMap hΓ x ∈ T from he.symm ▸ ht⟩

variable (hp : V.data.p (whole X) = 1) (hn : V.chosenPeriodMap hΓ ⁻¹' T ≠ univ)
include hs hp hn

theorem locus_combined_one : locus (V.chosenCombined hΓ T) = V.combinedPoints hΓ T := by
  rw [chosenCombined,V.chosenImageNumerical_eq,V.imageNumerical_eq_smooth hs,V.pathSpecial_eq_smooth hs,
    combinedPoints,exceptionalPoints,← V.locus_numerical_period_one hs hp]
  ext x
  constructor
  · intro hx
    obtain ⟨Y,hY | ⟨hY,hT⟩,hxY⟩ := mem_iUnion₂.mp hx
    · exact Or.inl (mem_iUnion₂.mpr ⟨Y,hY,hxY⟩)
    have hy : Y ≠ whole X := by
      rintro rfl
      exact hn (eq_univ_of_forall fun u => hT ⟨u,mem_univ u,rfl⟩)
    exact Or.inr ⟨(V.mem_groupDrop_iff_special_one hs hp x).mpr ⟨Y,hY,hy,hxY⟩,hT ⟨x,hxY,rfl⟩⟩
  rintro (hx | ⟨hx,ht⟩)
  · obtain ⟨Y,hY,hxY⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨Y,Or.inl hY,hxY⟩
  obtain ⟨Y,hY,hy,hxY⟩ := (V.mem_groupDrop_iff_special_one hs hp x).mp hx
  refine mem_iUnion₂.mpr ⟨Y,Or.inr ⟨hY,?_⟩,hxY⟩
  rintro _ ⟨u,hu,rfl⟩
  rw [V.chosenPeriodMap_constant_on hΓ hs (V.period_zero_of_proper_special_one hs hp hY hy) hu hxY]
  exact ht

theorem finite_union_iff_conclusion_one :
    FiniteUnion (V.chosenCombined hΓ T) ↔ V.ChosenConclusion hΓ T := by
  refine ⟨fun h => ?_,fun h => h.2.1.finiteUnion⟩
  have hF := h.finite_maximal
  rw [V.maximal_combined_one hs hΓ hp hn] at hF
  have hn' : whole X ∉ V.chosenCombined hΓ T := by
    intro hu
    have hh := (V.special_flat_of_combined_one hs hΓ hp hn hu).2
    omega
  have ha := finiteLocus_of_finite_max hs.1 (V.chosenImageNumerical hΓ)
    (hF.subset fun _ hz => Or.inl hz.1)
  have hb := finiteLocus_of_finite_max hs.1 (V.chosenCombined hΓ T) h.finite_maximal
  exact ⟨⟨ha,ha.ne_univ (fun hi => hn' (Or.inl hi))⟩,hb,hb.ne_univ hn'⟩

end ZilberPink.Coordinates.Variation
