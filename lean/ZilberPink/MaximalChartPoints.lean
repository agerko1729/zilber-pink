import ZilberPink.MaximalSlicePoints

/-!
# Generic immersivity and a point test in one affine chart
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace Variation

variable {A : ModelObj} {r : ℕ} (V : Variation A.M r)

open MvPolynomial GenericSlice

variable {j : Fin A.n} (hj : ∀ x, A.M.rep x j ≠ 0)

private def coordLine (i : Fin A.n) (x : A.X) : Line :=
  AffineLine.of (A.M.chart j x i) (by simp)

include hj in
private theorem regular_coordLine (i : Fin A.n) :
    A.M.RegularInCharts (AffineLine.model ∅) (coordLine (j:=j) i) := by
  intro x
  refine ⟨univ,j,0,![1,X i],fun _ => 1,isOpen_univ,mem_univ _,fun y _ =>
    ⟨hj y,one_ne_zero,fun k => ?_⟩⟩
  rw [AffineLine.chart_zero]
  fin_cases k
  · simp
  · change eval (A.M.chart j y) 1 ≠ 0 ∧
      A.M.chart j y i = eval (A.M.chart j y) (X i) / eval (A.M.chart j y) 1
    simp

include hj in
theorem orbitBound_of_maximalChart (he : V.data.p (whole A.X) = sdim (whole A.X))
    (hs : V.LowerSliceBound) (hn : ¬ Dense V.maximalPointDrops) : V.OpenOrbitBound := by
  let g := coordLine (A:=A) (j:=j)
  have hr := regular_coordLine hj
  have hi (x y : A.X) (h : ∀ i, g i x = g i y) : x = y :=
    A.M.eq_of_chart_eq (hj x) (hj y) (funext fun i => congrArg AffineLine.coord (h i))
  refine V.openOrbitBound_of_point_slices g hr hi he ?_ hs
  by_contra hb
  exact hn ((V.dense_maximalPointDrops g hr hi he hs hb 0).mono (fun _ hx => hx.1))

end Variation
end
end ZilberPink.Coordinates
