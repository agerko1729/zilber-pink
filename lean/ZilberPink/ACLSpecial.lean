import ZilberPink.ACLGroup
import ZilberPink.ACLPoints
import ZilberPink.ExceptionalPeriods
import ZilberPink.FiniteUnion

/-!
# Proper special subvarieties in period dimension one

All have constant period. A point lies on such a
subvariety exactly when its group dimension drops.
-/

namespace ZilberPink.Coordinates.Variation

open Set

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (hs : M.Smooth) {z : X} {Γ : Subgroup (RationalChange r)}
    (hΓ : V.monodromyGroup z ≤ Γ)
    {Y : Subvariety X} {T : Set (FlagQuotient V.label Γ)}

def groupDrop : Set X := {x | V.dimPointLie x < V.data.g (whole X)}

theorem groupDrop_of_chosen {x y : X} (hy : y ∈ V.groupDrop)
    (he : V.chosenPeriodMap hΓ x = V.chosenPeriodMap hΓ y) : x ∈ V.groupDrop := by
  change V.dimPointLie x < _
  rw [V.dimPointLie_eq_of_chosen hΓ he]
  exact hy

variable (hp : V.data.p (whole X) = 1)

include hs hp

theorem period_zero_of_proper_special_one (hy : Y ∈ V.data.special) (hn : Y ≠ whole X) :
    V.data.p Y = 0 := by
  have hh := V.period_lt_of_special_smooth hs hy hn
  have hi : 0 ≤ V.data.p Y := Int.natCast_nonneg _
  omega

theorem mem_groupDrop_iff_special_one (x : X) :
    x ∈ V.groupDrop ↔ ∃ Z ∈ V.data.special, Z ≠ whole X ∧ x ∈ (Z : Set X) := by
  letI := M.t1
  constructor
  · intro hx
    obtain ⟨Z,hZ,hle,he⟩ := V.exists_special_above hs.1 (point x)
    refine ⟨Z,hZ,?_,hle (mem_singleton x)⟩
    have hd := V.dimPointLie_eq_of_period_zero_smooth hs (V.period_point x) (mem_singleton x)
    rintro rfl
    change V.dimPointLie x < _ at hx
    omega
  rintro ⟨Z,hZ,hn,hx⟩
  change V.dimPointLie x < _
  rw [V.dimPointLie_eq_of_period_zero_smooth hs (V.period_zero_of_proper_special_one hs hp hZ hn) hx]
  exact lt_of_le_of_ne (V.group_mono (le_whole Z))
    (Ne.symm (hZ _ (lt_of_le_of_ne (le_whole Z) hn)))

theorem exceptionalPoints_subset_drop : V.exceptionalPoints ⊆ V.groupDrop := by
  unfold exceptionalPoints
  rw [← V.locus_numerical_period_one hs hp]
  intro x hx
  obtain ⟨Z,hZ,hx⟩ := mem_iUnion₂.mp hx
  exact (V.mem_groupDrop_iff_special_one hs hp x).mpr
    ⟨Z,hZ.1,fun h => lt_irrefl _ (h ▸ hZ.2),hx⟩

variable (hn : V.chosenPeriodMap hΓ ⁻¹' T ≠ univ)
include hn

theorem special_flat_of_combined_one (hY : Y ∈ V.chosenCombined hΓ T) :
    Y ∈ V.data.special ∧ V.data.p Y = 0 := by
  rw [chosenCombined,V.chosenImageNumerical_eq,V.imageNumerical_eq_smooth hs,V.pathSpecial_eq_smooth hs] at hY
  rcases hY with hY | ⟨hY,hT⟩
  · exact ⟨hY.1,V.period_zero_of_numerical_period_one hs hp hY⟩
  refine ⟨hY,V.period_zero_of_proper_special_one hs hp hY ?_⟩
  rintro rfl
  exact hn (eq_univ_of_forall fun x => hT ⟨x,mem_univ x,rfl⟩)

theorem maximal_combined_one : maximalMembers (V.chosenCombined hΓ T) = V.chosenCombined hΓ T := by
  refine Subset.antisymm (fun _ h => h.1) (fun _ h => ⟨h,fun Y hY hlt => ?_⟩)
  exact (V.special_flat_of_combined_one hs hΓ hp hn h).1 Y hlt
    (V.group_eq_of_period_zero_smooth hs (V.special_flat_of_combined_one hs hΓ hp hn hY).2 hlt.le).symm

end ZilberPink.Coordinates.Variation
