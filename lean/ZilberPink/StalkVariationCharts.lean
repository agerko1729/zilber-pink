import ZilberPink.StalkVariation
import ZilberPink.MarkedFlagSteps

/-!
# Pointwise splittings give compatible Hodge charts
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}

namespace StalkVariation

variable (D : StalkVariation M r) {H : X → X → Mat r}

/-- Pure splitting compatibility follows from equality of the stalk
steps and real change of marking. -/
def charts (h : D.Splits H) : SheafVariation M r where
  lattice := D.lattice
  frames := D.frames
  weight := D.weight
  label := D.label
  H := H
  Q := D.Q
  polarized i x hi := (h i x hi).1
  isometry i j x hi hj v u := by
    obtain ⟨a,rfl⟩ := ((D.frames.marking (M.point j)).complexCoordinates hj).surjective v
    obtain ⟨b,rfl⟩ := ((D.frames.marking (M.point j)).complexCoordinates hj).surjective u
    dsimp only
    rw [D.frames.complex_change hi hj,D.frames.complex_change hi hj,D.flat i x hi,D.flat j x hj]
  compatibility i j x hi hj p := by
    apply (D.frames.transition hi hj).piece_image_of_step (h j x hj).1 (h i x hi).1 _ p
    intro q
    rw [(h j x hj).2 q,(h i x hi).2 q]
    exact D.frames.map_chartStep D.F hi hj q
  sections x := by
    obtain ⟨d,P,hp⟩ := D.horizontal x
    refine ⟨d,P,horizontalSteps_iff.mp (hp.congr ?_)⟩
    have hx : M.Near x (fun y => M.point y ∈ D.frames.U (M.point x)) :=
      (M.eventually_point_iff _ _).mp ((D.frames.U _).isOpen.mem_nhds (D.frames.covers _))
    filter_upwards [P.plot.eventually_of_near (P.center.symm ▸ hx)] with t ht
    rw [P.center] at ht
    exact funext fun p => ((h x (P.g t) ht).2 p).symm

variable (h : D.Splits H)

abbrev system : Variation M r := (D.charts h).variation

/-- Choose a polarized splitting in each marked fiber. The filtration
is intrinsic. At every domain level the entire family of atypical
subvarieties is independent of these choices by `splitting_atypical`. -/
def atlas : Variation M r := D.system D.exists_splitting.choose_spec

end StalkVariation
end
end ZilberPink.Coordinates
