import ZilberPink.IntegralSheafFrames

/-!
# Integral overlap matrices are locally constant
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open TopologicalSpace CategoryTheory Opposite

namespace LatticeSheaf

variable {B : TopCat.{0}} {r : ℕ}

namespace Frames

variable {S : B.Presheaf AddCommGrpCat.{0}} (F : Frames S r) {i j x : B}

theorem coordinates (hi : x ∈ F.U i) (hj : x ∈ F.U j) (v : Fiber r) :
    (F.change i j x).mulVec v = ((F.marking i).fiber hi).symm (S.germ (F.U j) x hj ((F.marking j).basisSections v)) :=
  ((F.marking i).fiber hi).eq_symm_apply.mpr (F.agrees i j x hi hj v)

theorem locallyConstant (hi : x ∈ F.U i) (hj : x ∈ F.U j) :
    ∀ᶠ y in 𝓝 x, F.change i j y = F.change i j x := by
  have hh (q : Fin r) : ∀ᶠ y in 𝓝 x, (F.change i j y).col q = (F.change i j x).col q := by
    let v : Fiber r := Pi.single q 1
    filter_upwards [(F.U i).isOpen.mem_nhds hi,(F.U j).isOpen.mem_nhds hj,
      (F.marking i).locally_constant hi hj ((F.marking j).basisSections v)] with y hu hv he
    have h := (F.coordinates hu hv v).trans ((he hu hv).trans (F.coordinates hi hj v).symm)
    simpa only [v,Matrix.mulVec_single_one] using h
  filter_upwards [eventually_all.mpr hh] with y hy
  exact funext fun p => funext fun q => congrFun (hy q) p

end Frames

end LatticeSheaf
end
end ZilberPink.Coordinates
