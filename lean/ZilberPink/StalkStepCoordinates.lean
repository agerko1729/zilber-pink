import ZilberPink.IntegralSheafComplex
import ZilberPink.StalkSectionData

/-!
# A filtration on the complexified stalks in flat markings
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open TopologicalSpace CategoryTheory Opposite

namespace LatticeSheaf

variable {B : TopCat.{0}} {r : ℕ}

variable (S : B.Presheaf AddCommGrpCat.{0})

abbrev StalkSteps := ∀ x : B, ℤ → Submodule ℂ (ComplexStalk S x)

namespace Frames

variable {S} (F : Frames S r) (G : StalkSteps S) {i j x : B}

def chartStep (i x : B) (p : ℤ) : Set (Vec r) := by
  classical
  exact if h : x ∈ F.U i then (F.marking i).complexCoordinates h '' (G x p : Set _) else ∅

theorem chartStep_eq (hi : x ∈ F.U i) (p : ℤ) :
    F.chartStep G i x p = (F.marking i).complexCoordinates hi '' (G x p : Set _) := by
  simp only [chartStep,dif_pos hi]

theorem map_chartStep (hi : x ∈ F.U i) (hj : x ∈ F.U j) (p : ℤ) :
    ((F.change i j x).map (Int.castRingHom ℂ)).mulVec '' F.chartStep G j x p = F.chartStep G i x p := by
  rw [F.chartStep_eq G hi,F.chartStep_eq G hj,← image_comp]
  exact congrArg (fun f => f '' (G x p : Set _)) (funext (F.complex_change hi hj))

def transition (hi : x ∈ F.U i) (hj : x ∈ F.U j) : RationalChange r where
  l := (F.change i j x).map (Int.castRingHom ℂ)
  v := (F.change j i x).map (Int.castRingHom ℂ)
  lv := by rw [← Matrix.map_mul,F.cocycle hi hj hi,F.id_change hi]; simp
  vl := by rw [← Matrix.map_mul,F.cocycle hj hi hj,F.id_change hj]; simp
  l_rat u v := ⟨F.change i j x u v,by simp⟩
  v_rat u v := ⟨F.change j i x u v,by simp⟩

end Frames

end LatticeSheaf
end
end ZilberPink.Coordinates
