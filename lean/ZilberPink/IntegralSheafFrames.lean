import ZilberPink.IntegralSheafMarking

/-!
# Changes of marking and the lattice local system condition
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open TopologicalSpace CategoryTheory Opposite

namespace LatticeSheaf

variable {B : TopCat.{0}} {r : ℕ}

variable (S : B.Presheaf AddCommGrpCat.{0})

def LocallyMarked (r : ℕ) : Prop :=
  ∀ x : B, ∃ U : Opens B, x ∈ U ∧ Nonempty (Marking S r U)

/-- Changes are determined on overlaps by evaluating genuine sections
in the stalk. Off overlaps their values are immaterial. -/
structure Frames (r : ℕ) where
  U : B → Opens B
  covers : ∀ i, i ∈ U i
  marking : ∀ i, Marking S r (U i)
  change : B → B → B → Change r
  agrees : ∀ i j x (hi : x ∈ U i) (hj : x ∈ U j) v,
    (marking i).fiber hi ((change i j x).mulVec v) = (marking j).fiber hj v

theorem locallyMarked_iff : LocallyMarked S r ↔ Nonempty (Frames S r) := by
  classical
  refine ⟨fun h => ?_,fun ⟨F⟩ x => ⟨F.U x,F.covers x,⟨F.marking x⟩⟩⟩
  choose U hu hv using h
  let P := fun x => (hv x).some
  let C := fun i j x => if hx : x ∈ U i ∧ x ∈ U j then
    LinearMap.toMatrix' (((P j).fiber hx.2).trans ((P i).fiber hx.1).symm).toLinearMap else 0
  refine ⟨⟨U,hu,P,C,fun i j x hi hj v => ?_⟩⟩
  simp only [C,dif_pos (And.intro hi hj),LinearMap.toMatrix'_mulVec]
  exact ((P i).fiber hi).apply_symm_apply _

namespace Frames

variable {S} (F : Frames S r) {i j k x : B}

theorem id_change (hi : x ∈ F.U i) : F.change i i x = 1 := by
  refine Matrix.ext_iff_mulVec.mpr fun v => ?_
  rw [Matrix.one_mulVec]
  exact ((F.marking i).fiber hi).injective (F.agrees i i x hi hi v)

theorem cocycle (hi : x ∈ F.U i) (hj : x ∈ F.U j) (hk : x ∈ F.U k) :
    F.change i j x * F.change j k x = F.change i k x := by
  refine Matrix.ext_iff_mulVec.mpr fun v => ((F.marking i).fiber hi).injective ?_
  rw [← Matrix.mulVec_mulVec,F.agrees i j x hi hj,F.agrees j k x hj hk,F.agrees i k x hi hk]

end Frames

end LatticeSheaf
end
end ZilberPink.Coordinates
