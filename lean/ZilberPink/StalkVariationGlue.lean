import ZilberPink.StalkVariationCharts
import ZilberPink.ACLFlag
import ZilberPink.OrbitRank

/-!
# Gluing the polarization and filtration on complexified stalks
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}

namespace SheafVariation

open LatticeSheaf
variable (D : SheafVariation M r)

def coordinates (x : M.analyticBase) : ComplexStalk D.lattice.presheaf x ≃ₗ[ℂ] Vec r :=
  (D.frames.marking x).complexCoordinates (D.frames.covers x)

def stalkSteps : StalkSteps D.lattice.presheaf :=
  fun x p => (stepSpace D.label (D.H (M.value x) (M.value x)) p).comap (D.coordinates x).toLinearMap

def form (x : M.analyticBase) (u v : ComplexStalk D.lattice.presheaf x) : ℂ :=
  pairing (D.Q (M.value x)) (D.coordinates x u) (D.coordinates x v)

theorem chartStep_self (x : X) (p : ℤ) :
    D.frames.chartStep D.stalkSteps (M.point x) (M.point x) p = step D.label (D.H x x) p := by
  rw [D.frames.chartStep_eq D.stalkSteps (D.frames.covers (M.point x))]
  exact image_preimage_eq (step D.label (D.H x x) p) (D.coordinates (M.point x)).surjective

theorem chartStep_eq {i x : X} (hi : M.point x ∈ D.frames.U (M.point i)) (p : ℤ) :
    D.frames.chartStep D.stalkSteps (M.point i) (M.point x) p = step D.label (D.H i x) p := by
  have hx := D.frames.covers (M.point x)
  rw [← D.frames.map_chartStep D.stalkSteps hi hx,D.chartStep_self]
  exact (D.frames.transition hi hx).step_image (D.polarized x x hx).basis (D.polarized i x hi).basis
    (D.compatibility i x x hi hx) p

theorem chartForm {i x : X} (hi : M.point x ∈ D.frames.U (M.point i))
    (u v : ComplexStalk D.lattice.presheaf (M.point x)) :
    pairing (D.Q i) ((D.frames.marking (M.point i)).complexCoordinates hi u)
      ((D.frames.marking (M.point i)).complexCoordinates hi v) = D.form (M.point x) u v := by
  have hx := D.frames.covers (M.point x)
  rw [← D.frames.complex_change hi hx u,← D.frames.complex_change hi hx v]
  exact D.isometry i x x hi hx _ _

end SheafVariation
end
end ZilberPink.Coordinates
