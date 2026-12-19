import ZilberPink.PeriodCodeDimension
import ZilberPink.PeriodGeometry
import ZilberPink.PeriodSheafAtypical

/-!
# A finite decomposition computes the dimension tests on the entire base
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace Variation.PeriodCode

variable {A : ModelObj} {r : ℕ} {V : Variation A.M r} {z : A.X} {Γ : Subgroup (RationalChange r)}
  {hg : V.monodromyGroup z ≤ Γ} (D : V.PeriodCode hg) (hl : V.DomainLevel A.smooth z Γ)
  (Y : Subvariety A.X)

def defect : ℤ := V.data.a Y - sSup (D.dimensions Y)

include hl in
theorem defect_eq : D.defect Y = V.data.δ Y := by
  rw [defect,(D.greatest hl Y).csSup_eq]
  rfl

def atypical (S : Set A.X) : Set (Subvariety A.X) :=
  {Z | Z ∈ V.pathSpecial ∧ (D.defect Z < D.defect (whole A.X) ∨ (Z : Set A.X) ⊆ S)}

theorem atypical_eq : V.atypicalBySheaf A.smooth hg hl =
    D.atypical (V.chosenPeriodMap hg ⁻¹' V.hodgeSingular hg) := by
  rw [V.atypicalBySheaf_eq]
  ext Z
  simp only [atypical,atypicalByDimension,mem_setOf_eq,D.defect_eq hl,V.geometricDefect_iff A.smooth hg hl]
  refine and_congr_right fun _ => or_congr ?_ ?_
  · exact ⟨fun ⟨_,_,h,k,l⟩ => h ▸ k ▸ l,fun h => ⟨_,_,rfl,rfl,h⟩⟩
  rw [V.hodgePeriodImage_eq hg A.smooth Z]
  constructor
  · intro h y hy
    exact (V.mem_hodgeSingular_iff hg A.smooth y).mpr (h _ ⟨A.M.point y,hy,rfl⟩)
  rintro h _ ⟨y,hy,rfl⟩
  exact (V.mem_hodgeSingular_iff hg A.smooth (A.M.value y)).mp (h hy)

/-- The singular input is a closed subset of the base. The code
need not model the analytic singularities of the image. -/
theorem exists_test :
    ∃ D : V.PeriodCode hg, ∃ S : Set A.X, IsClosed S ∧ S ≠ univ ∧
      V.atypicalBySheaf A.smooth hg hl = D.atypical S := by
  obtain ⟨C⟩ := V.exists_periodCode hg hl
  have h := V.domainGeometry A.smooth hg hl
  exact ⟨C,_,h.2.1,h.2.2,C.atypical_eq hl⟩

end Variation.PeriodCode
end
end ZilberPink.Coordinates
