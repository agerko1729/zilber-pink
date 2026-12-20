import ZilberPink.GradingLieRows
import ZilberPink.GradingOrbit

/-!
# Hodge orbit dimensions from rational linear relations on a single grading matrix
-/

namespace ZilberPink.Coordinates.GradingLie

open Function Set Filter
open scoped Topology
noncomputable section

open Module
variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {B : Mat r} {R : Submodule ℂ (Mat r)}

open GradeProjection
variable {Q : Matrix (Fin r) (Fin r) ℚ}

/-- Start with the common nullspace of the rational rows, then
close under brackets. Finally measure the rank of the commutator
with the given matrix on that space. -/
def rowRank (A : Mat r) (S : Set (Row r)) : ℤ :=
  finrank ℂ ((hull (space S)).map (bracket A))

def rank (A : Mat r) : ℤ := rowRank A (value A).ker

theorem rank_eq (A : Mat r) : rank A = (finrank ℂ ((generated A).map (bracket A)) : ℤ) := by
  rw [rank,rowRank,space_eq (Submodule.span_eq _)]
  rfl

theorem rank_of_span {S : Set (Row r)} {A : Mat r} (he : Submodule.span ℚ S = (value A).ker) :
    rowRank A S = rank A := by rw [rowRank,space_eq he,rank_eq]; rfl

theorem rank_of_polarized (hB : Polarized w a Q B) : rank (grade w a B) =
    2 * Filtered.rank (parabolicSpace a B) (lieSpace (rational_pointGroup w a B hB.basis)) := by
  rw [rank_eq,map_generated w a hB.basis]
  exact grading_orbit_rank _ hB (torus_le_pointGroup _ _ _)

variable {X : Type*} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}

def fiber (V : Variation M r) (x : X) : Mat r := grade V.weight V.label (V.H x x)

theorem rank_fiber (V : Variation M r) (x : X) : rank (fiber V x) = 2 * V.pointOrbitRank x :=
  rank_of_polarized (V.polarized x x (V.covers x))

theorem rank_max [IrreducibleSpace X] (V : Variation M r) (Y : Subvariety X) :
    IsGreatest ((fun x => rank (fiber V x)) '' (Y : Set X)) (2 * V.data.a Y) := by
  obtain ⟨⟨x,hx,he⟩,hh⟩ := V.domain_isGreatest Y
  refine ⟨⟨x,hx,(rank_fiber V x).trans (congrArg _ he)⟩,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  have ht := hh ⟨y,hy,rfl⟩
  dsimp only
  rw [rank_fiber]
  omega

end
end ZilberPink.Coordinates.GradingLie
