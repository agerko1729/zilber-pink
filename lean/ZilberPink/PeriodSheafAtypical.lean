import ZilberPink.PeriodSheafDefect

/-!
# The entire-image singularity clause at a fixed level
-/

namespace ZilberPink.Coordinates.Variation

open Function Set Filter
open scoped Topology
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
  {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
  {Γ : Subgroup (RationalChange r)}

variable [IrreducibleSpace X] {V : Variation M r} {x z : X}

open DomainQuotient TopologicalSpace

variable (V : Variation M r) (hs : M.Smooth) (hΓ : V.monodromyGroup z ≤ Γ) (hl : V.DomainLevel hs z Γ)

/-- The level is the same in both clauses. Singularity is tested
in the closure of the period image of the whole base. -/
def atypicalBySheaf : Set (Subvariety X) :=
  {Y | Y ∈ V.pathSpecial ∧
    ((∃ δ e, V.SheafDefect hs hΓ hl Y δ ∧ V.SheafDefect hs hΓ hl (whole X) e ∧ δ < e) ∨
      ∀ t : V.periodClosure hΓ (whole X), t.val ∈ V.domainPeriodImage hΓ (V.hodgeDomain z) Y →
        ¬ ∃ k, (V.periodFunctions hs hΓ hl (whole X)).HasCoordinates t k)}

theorem atypicalBySheaf_eq : V.atypicalBySheaf hs hΓ hl = V.atypicalByDimension hΓ := by
  have hh (Y : Subvariety X) : V.domainPeriodImage hΓ (V.hodgeDomain z) Y ⊆ V.periodClosure hΓ (whole X) := by
    intro t ht
    apply subset_closure
    exact image_mono (subset_univ _) ht
  have hi (Y : Subvariety X) :
      (∀ t : V.periodClosure hΓ (whole X), t.val ∈ V.domainPeriodImage hΓ (V.hodgeDomain z) Y →
        ¬ ∃ k, (V.periodFunctions hs hΓ hl (whole X)).HasCoordinates t k) ↔
      ∀ t ∈ V.domainPeriodImage hΓ (V.hodgeDomain z) Y, ¬ ∃ k, Regular (V.periodClosure hΓ (whole X)) t k := by
    constructor
    · rintro h t ht ⟨k,hk⟩
      let y : V.periodClosure hΓ (whole X) := ⟨t,hh Y ht⟩
      exact h y ht ⟨k,(V.regular_iff_periodCoordinates hs hΓ hl (whole X) y k).mp hk⟩
    rintro h t ht ⟨k,hk⟩
    exact h t.val ht ⟨k,(V.regular_iff_periodCoordinates hs hΓ hl (whole X) t k).mpr hk⟩
  ext Y
  simp only [atypicalBySheaf,atypicalByDimension,mem_setOf_eq,sheafDefect_iff,hi,periodClosure]
end
end ZilberPink.Coordinates.Variation
