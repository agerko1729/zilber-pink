import ZilberPink.BKUImages
import ZilberPink.PeriodGeometry

/-!
# The singularity clause contributes only finitely many divisors
-/

namespace ZilberPink.Coordinates.BKU

open Function Set Filter
open scoped Topology
noncomputable section

open DomainQuotient

variable (B : ModelObj) {r : ℕ} (V : Variation B.M r) {z : B.X}
    {Γ : Subgroup (RationalChange r)} (hg : V.monodromyGroup z ≤ Γ) (hl : V.DomainLevel B.smooth z Γ)

theorem finite_in_closed {S : Set B.X} (hS : IsClosed S) (hn : S ≠ univ) :
    {Y : Subvariety B.X | (Y : Set B.X) ⊆ S ∧ sdim (whole B.X) ≤ sdim Y + 1}.Finite := by
  letI := B.M.noetherian
  refine (finite_maximalMembers_inside hS).subset ?_
  rintro Y ⟨hY,hy⟩
  refine ⟨hY,fun Z hZ hlt => ?_⟩
  have he : Z ≠ whole B.X := by
    rintro rfl
    exact hn (eq_univ_of_subset hZ rfl)
  have h₁ := sdim_strictMono B.smooth.1 hlt
  have h₂ := sdim_strictMono B.smooth.1 (lt_of_le_of_ne (le_whole Z) he)
  omega

include hl in
/-- The entire inverse image of the singular locus of the
period closure is proper Zariski closed at this level. -/
theorem finite_divisors_of_period_drop (R : Set (Subvariety B.X))
    (hd : ∀ Y ∈ R, sdim (whole B.X) ≤ sdim Y + 1)
    (hf : {Y ∈ R | V.data.δ Y < V.data.δ (whole B.X)}.Finite) :
    (R ∩ V.atypicalByDimension hg).Finite := by
  have h := V.domainGeometry B.smooth hg hl
  have hs := finite_in_closed B h.2.1 h.2.2
  rw [V.atypicalByDimension_eq B.smooth hg hl,Variation.chosenCombined,
    V.chosenImageNumerical_eq,V.imageNumerical_eq_smooth B.smooth]
  refine (hf.union hs).subset ?_
  rintro Y ⟨hy,hn | ⟨_,ht⟩⟩
  · exact Or.inl ⟨hy,hn.2⟩
  exact Or.inr ⟨image_subset_iff.mp ht,hd Y hy⟩

end
end ZilberPink.Coordinates.BKU
