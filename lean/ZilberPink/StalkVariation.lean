import ZilberPink.StalkStepCoordinates
import ZilberPink.SheafHodgeVariation

/-!
# Integral variations with filtrations on complexified stalks
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}

open LatticeSheaf

/-- A free integral lattice sheaf, subspaces of its complexified
stalks, and a flat polarizing form. The Hodge type is specified by
the list of first indices. Pointwise purity demands existence of
a polarized splitting, with no regularity of the splitting. -/
structure StalkVariation (M : ProjectiveModel X n) (r : ℕ) where
  lattice : M.analyticBase.Sheaf AddCommGrpCat.{0}
  frames : Frames lattice.presheaf r
  weight : ℤ
  label : Fin r → ℤ
  F : StalkSteps lattice.presheaf
  form : ∀ x, ComplexStalk lattice.presheaf x → ComplexStalk lattice.presheaf x → ℂ
  Q : X → Matrix (Fin r) (Fin r) ℚ
  flat : ∀ (i x : X) (h : M.point x ∈ frames.U (M.point i)) u v,
    pairing (Q i) ((frames.marking (M.point i)).complexCoordinates h u)
      ((frames.marking (M.point i)).complexCoordinates h v) = form (M.point x) u v
  pure : ∀ (i x : X), M.point x ∈ frames.U (M.point i) → ∃ B : Mat r,
    Polarized weight label (Q i) B ∧ ∀ p, step label B p = frames.chartStep F (M.point i) (M.point x) p
  horizontal : ∀ x, ∃ (d : ℕ) (P : M.LocalPlot univ x d),
    HorizontalSteps (fun t => frames.chartStep F (M.point x) (M.point (P.g t)))

namespace StalkVariation

variable (D : StalkVariation M r)

def Splits (H : X → X → Mat r) : Prop :=
  ∀ i x, M.point x ∈ D.frames.U (M.point i) → Polarized D.weight D.label (D.Q i) (H i x) ∧
    ∀ p, step D.label (H i x) p = D.frames.chartStep D.F (M.point i) (M.point x) p

theorem exists_splitting : ∃ H, D.Splits H := by
  classical
  refine ⟨fun i x => if h : M.point x ∈ D.frames.U (M.point i) then (D.pure i x h).choose else 0,?_⟩
  intro i x hi
  simpa only [dif_pos hi] using (D.pure i x hi).choose_spec

end StalkVariation
end
end ZilberPink.Coordinates
