import ZilberPink.LegendreReciprocalFinite

/-!
# The combined exceptional family on the reciprocal curve
-/

namespace ZilberPink.Legendre.Reciprocal

open Set Coordinates AffineLine
noncomputable section

variable {z : Line} {Γ : Subgroup (RationalChange 4)}
    (hΓ : system.monodromyGroup z ≤ Γ) (hl : system.DomainLevel (smooth _) z Γ)

theorem finite_combined :
    (system.atypicalBySheaf (smooth _) hΓ hl).Finite ∧
      (locus (system.atypicalBySheaf (smooth _) hΓ hl)).Finite := by
  let U := system.atypicalBySheaf (smooth _) hΓ hl
  have hu : FiniteLocus U ∧ locus U ≠ univ := by
    unfold U
    rw [system.atypicalBySheaf_eq,system.atypicalByDimension_eq (smooth _) hΓ hl]
    exact (system.chosen_of_finiteOptima (smooth _) hΓ hl finiteOptima).2
  have ht : (locus U).Finite := (model poles).finite_proper_curve (sdim_whole poles).le hu.1.2.2
    (subset_univ _) (fun h => hu.2 (eq_univ_of_univ_subset h))
  refine ⟨(ht.image point).subset ?_,ht⟩
  intro Y hY
  have hn : Y ≠ whole Line := by
    rintro rfl
    exact hu.2 (eq_univ_of_forall fun t => mem_iUnion₂.mpr ⟨_,hY,mem_univ t⟩)
  obtain ⟨x,rfl⟩ := eq_point_of_lt_curve (smooth poles).1 (sdim_whole poles).le hn
  exact ⟨x,mem_iUnion₂.mpr ⟨_,hY,mem_singleton x⟩,rfl⟩

end
end ZilberPink.Legendre.Reciprocal
