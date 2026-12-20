import ZilberPink.RigidDataDescent
import ZilberPink.ConjugateBelyiReduction

/-!
# One countable set of scalar coefficients on the thrice-punctured sphere
-/

namespace ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered

open Function Set Filter Coordinates PlaneVariation LogDegree Matrix
open PathCover PlaneFlag FrameTuple FreeCoordinates BoundaryFamily RealizedFamily GaugeFamily ArithmeticKernel
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r h l : ℕ} {d : Fin r → ℤ} {W : Slots d l → Ring h}
    {v : Vec h → Fin l → ℂ} {y : Vec (h+r*r)} {P : Finset ℂ} {x : ℂ}

namespace RigidData

/-- The ordinary point is minus one. Only weight zero and no auxiliary
coordinates are needed. No entry of the marking itself is included. -/
def threePointEntries : Set ℂ := ⋃ r, entries {0,1} (-1) 0 r 0

def threePointNumerators : Set ℂ := ⋃ r, numerators {0,1} (-1) 0 r 0

theorem countable_threePointEntries : threePointEntries.Countable :=
  countable_iUnion fun _ => countable_entries

theorem countable_threePointNumerators : threePointNumerators.Countable :=
  countable_iUnion fun _ => countable_numerators

private theorem at_three_points {E : ℕ → Set ℂ}
    (he : ∀ r, (∀ V : Variation (AffineLine.model {0,1}) r, V.weight = 0 → ArithmeticConnection V) ↔
      ∀ a ∈ E r, IsAlgebraic ℚ a) :
    ThreePointConnections ↔ ∀ a ∈ ⋃ r, E r, IsAlgebraic ℚ a := by
  constructor
  · intro h a ha
    obtain ⟨r,hr⟩ := mem_iUnion.mp ha
    exact (he r).mp (fun V hV => h ⟨r,V,hV⟩) a hr
  rintro h ⟨r,V,hV⟩
  exact (he r).mpr (fun a ha => h a (mem_iUnion_of_mem r ha)) V hV

theorem threePointConnections_iff_entries :
    ThreePointConnections ↔ ∀ a ∈ threePointEntries, IsAlgebraic ℚ a :=
  at_three_points fun _ => entries_iff AffineLine.algebraic_zero_one (by norm_num) isAlgebraic_one.neg

theorem threePointConnections_iff_numerators :
    ThreePointConnections ↔ ∀ a ∈ threePointNumerators, IsAlgebraic ℚ a :=
  at_three_points fun _ => numerators_iff AffineLine.algebraic_zero_one (by norm_num) isAlgebraic_one.neg

end RigidData

end
end ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered
