import ZilberPink.IntegralSheafIso
import ZilberPink.IntegralSheafCocycle
import ZilberPink.FiltrationTransversality
import ZilberPink.LocalLattice

/-!
# Integral lattice sheaves with a polarized transverse holomorphic filtration
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}

abbrev ProjectiveModel.analyticBase (M : ProjectiveModel X n) := TopCat.of M.Points

/-- A local integral basis of sections marks the stalks of a sheaf
of abelian groups. Each Q is a flat polarization in that basis.
The H columns split each fiber and need not be holomorphic.
Holomorphic generation and Griffiths transversality are tested in
one local chart per point, on arbitrary holomorphic section germs. -/
structure SheafVariation (M : ProjectiveModel X n) (r : ℕ) where
  lattice : M.analyticBase.Sheaf AddCommGrpCat.{0}
  frames : LatticeSheaf.Frames lattice.presheaf r
  weight : ℤ
  label : Fin r → ℤ
  Q : X → Matrix (Fin r) (Fin r) ℚ
  H : X → X → Mat r
  polarized : ∀ i x, M.point x ∈ frames.U (M.point i) → Polarized weight label (Q i) (H i x)
  isometry : ∀ i j x, M.point x ∈ frames.U (M.point i) → M.point x ∈ frames.U (M.point j) → ∀ v u,
    let T := (frames.change (M.point i) (M.point j) (M.point x)).map (Int.castRingHom ℂ)
    pairing (Q i) (T.mulVec v) (T.mulVec u) = pairing (Q j) v u
  compatibility : ∀ i j x, M.point x ∈ frames.U (M.point i) → M.point x ∈ frames.U (M.point j) → ∀ p,
    ((frames.change (M.point i) (M.point j) (M.point x)).map (Int.castRingHom ℂ)).mulVec '' piece label (H j x) p =
      piece label (H i x) p
  sections : ∀ x, ∃ (d : ℕ) (P : M.LocalPlot univ x d),
    GeneratedSections label (H x ∘ P.g) ∧ TransverseSections label (H x ∘ P.g)

namespace SheafVariation

variable (D : SheafVariation M r)

def patch (i : X) : Set X := {x | M.point x ∈ D.frames.U (M.point i)}

def change (i j x : X) : LatticeSheaf.Change r :=
  D.frames.change (M.point i) (M.point j) (M.point x)

theorem openPatch {i x : X} (hi : x ∈ D.patch i) : M.Near x (fun y => y ∈ D.patch i) :=
  (M.eventually_point_iff _ _).mp ((D.frames.U (M.point i)).isOpen.mem_nhds hi)

theorem near_change {i j x : X} (hi : x ∈ D.patch i) (hj : x ∈ D.patch j) :
    M.Near x (fun y => D.change i j y = D.change i j x) :=
  (M.eventually_point_iff _ _).mp (D.frames.locallyConstant hi hj)

end SheafVariation
end
end ZilberPink.Coordinates
