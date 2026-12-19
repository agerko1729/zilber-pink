import ZilberPink.RHRotation
import ZilberPink.LocalLattice

/-!
# Constructing an integral variation from rotation data

Start with an integral local system, a flat rational polarization
and compatible pointwise splittings. One chart in the preferred
marking at each point suffices for the infinitesimal tests.
-/

namespace ZilberPink.Coordinates.LatticeAtlas.PointData

open Bundle Filter
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n r d : ℕ} {M : ProjectiveModel X n}
    {E : M.Points → Type*} [∀ x, AddCommGroup (E x)]
    [TopologicalSpace (TotalSpace (Fin r → ℤ) E)] {L : LatticeAtlas M r E} (D : L.PointData)

/-- Adapted frames can be chosen independently for each chart. -/
def DifferentialCharts (d : ℕ) : Prop :=
  ∀ x, ∃ (P : M.LocalPlot Set.univ x d) (H : Vec d → Mat r), HorizontalDifferential D.label H ∧
    ∀ᶠ t in 𝓝 0, ∀ p, step D.label (H t) p = step D.label (D.H x (P.g t)) p

/-- Parallelism and the two rotation weights are checked in
local flat coordinates, with no regularity condition on the
pointwise bases of the Hodge summands. -/
def RotationCharts (d : ℕ) : Prop :=
  ∀ x, ∃ (P : M.LocalPlot Set.univ x d) (θ : Vec d → Vec d →ₗ[ℂ] Mat r) (η : Vec d → Vec d → Mat r),
    RotationDifferential D.label (D.H x ∘ P.g) θ η

variable {D}

theorem RotationCharts.differential (h : D.RotationCharts d) : D.DifferentialCharts d := by
  intro x
  obtain ⟨P, θ, η, ht⟩ := h x
  obtain ⟨H, _, hd, he⟩ := ht.exists_adapted
  exact ⟨P, H, hd, he⟩

def DifferentialCharts.localData (h : D.DifferentialCharts d) : L.LocalHodgeData d where
  toPointData := D
  chartFrame x := by
    obtain ⟨P, H, hd, he⟩ := h x
    exact ⟨P, hd.exists_horizontalFrame he⟩

noncomputable def DifferentialCharts.variation (h : D.DifferentialCharts d) : Variation M r :=
  L.variation h.localData.toHodgeData

noncomputable def RotationCharts.variation (h : D.RotationCharts d) : Variation M r :=
  h.differential.variation

/-- The construction leaves the local system, polarization
and pointwise Hodge splittings unchanged. -/
theorem RotationCharts.variation_data (h : D.RotationCharts d) :
    h.variation.weight = D.weight ∧ h.variation.label = D.label ∧ h.variation.patch = L.patch ∧
    h.variation.change = L.change ∧ h.variation.Q = D.Q ∧ h.variation.H = D.H :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end ZilberPink.Coordinates.LatticeAtlas.PointData
