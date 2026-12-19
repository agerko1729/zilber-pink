import ZilberPink.SubperiodOrbit
import ZilberPink.SmoothImage

/-!
# Dimension of the domain slice at a generic point
-/

namespace ZilberPink.Coordinates.Variation

open Function Set Filter
open scoped Topology
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
  {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
  {Γ : Subgroup (RationalChange r)}

variable [IrreducibleSpace X] {V : Variation M r} {x z : X}

open ComplexGerms DomainQuotient
open scoped Matrix.Norms.Elementwise

variable (V : Variation M r)

def RegularOrbit (x : X) (d : ℕ) : Prop :=
  RegularAt (flagSlice V.label (orbitFrames V.label (realIdentityGroup (V.markedGroup x x)) (V.H x x))
    (V.H x x)) 1 d

theorem regularOrbit_iff {Y : Subvariety X} (hs : M.Smooth) (hx : V.GenericByPaths Y x) (d : ℕ) :
    V.RegularOrbit x d ↔ d = (V.data.a Y).toNat := by
  obtain ⟨hy,hr⟩ := (V.genericByPaths_iff_smooth hs).mp hx
  have hp : V.RegularOrbit x (V.data.a Y).toNat := by
    rw [← V.orbit_of_max_group_smooth hs hy hr,V.chart_orbitRank (V.covers x)]
    exact (V.markedGroup_rational (V.covers x)).regularAt_realOrbit
      (V.polarized x x (V.covers x)) (torus_le_pointGroup _ _ _)
  exact ⟨fun h => matrix_dimension h hp,fun e => e.symm ▸ hp⟩
end
end ZilberPink.Coordinates.Variation
