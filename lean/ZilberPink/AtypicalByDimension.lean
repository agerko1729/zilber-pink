import ZilberPink.SubperiodDefect
import ZilberPink.PeriodReachConclusion

/-!
# Atypicality by complex dimension and singularities of the whole image
-/

namespace ZilberPink.Coordinates.Variation

open Function Set Filter
open scoped Topology
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
  {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
  {Γ : Subgroup (RationalChange r)}

variable [IrreducibleSpace X] {V : Variation M r} {x z : X}

open ArcResolution DomainQuotient ComplexGerms
variable (V : Variation M r) (hs : M.Smooth) (hΓ : V.monodromyGroup z ≤ Γ)
  (hl : V.DomainLevel hs z Γ)
  {b : DomainQuotient Γ (V.hodgeDomain z)} {d k : ℕ}

include hl

/-- Both tests use the same quotient. For the singularity clause the
whole image of the subvariety must lie in the nonregular part of
the closure of the period image of the base. -/
def atypicalByDimension : Set (Subvariety X) :=
  {Y | Y ∈ V.pathSpecial ∧
    ((∃ δ e, V.GeometricDefect hΓ Y δ ∧ V.GeometricDefect hΓ (whole X) e ∧ δ < e) ∨
      ∀ t ∈ V.domainPeriodImage hΓ (V.hodgeDomain z) Y,
        ¬ ∃ k, Regular (closure (V.domainPeriodImage hΓ (V.hodgeDomain z) (whole X))) t k)}

theorem atypicalByDimension_eq :
    V.atypicalByDimension hΓ = V.chosenCombined hΓ (V.hodgeSingular hΓ) := by
  have hd (Y : Subvariety X) (δ : ℤ) : V.GeometricDefect hΓ Y δ ↔ V.chosenImageDefect hΓ Y δ :=
    (V.geometricDefect_iff hs hΓ hl Y δ).trans ((V.chosenImageDefect_iff hΓ Y δ).trans
      (V.imageDefect_iff_smooth hs z δ)).symm
  have hi (Y : Subvariety X) :
      (∀ t ∈ V.domainPeriodImage hΓ (V.hodgeDomain z) Y,
        ¬ ∃ k, Regular (closure (V.domainPeriodImage hΓ (V.hodgeDomain z) (whole X))) t k) ↔
        V.chosenPeriodMap hΓ '' (Y : Set X) ⊆ V.hodgeSingular hΓ := by
    rw [V.hodgePeriodImage_eq hΓ hs Y]
    constructor
    · rintro h _ ⟨y,hy,rfl⟩
      exact (V.mem_hodgeSingular_iff hΓ hs y).mpr (h _ ⟨M.point y,hy,rfl⟩)
    rintro h _ ⟨y,hy,rfl⟩
    exact (V.mem_hodgeSingular_iff hΓ hs (M.value y)).mp (h ⟨_,hy,rfl⟩)
  ext Y
  simp only [atypicalByDimension,chosenCombined,chosenImageNumerical,mem_union,mem_setOf_eq,hd,hi,and_or_left]
end
end ZilberPink.Coordinates.Variation
