import ZilberPink.ParameterCurveModel
import ZilberPink.UFImageDimension

/-!
# Dimension of the image of a nonconstant map from a root component
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open Separation Polynomial
namespace Equation

open Coordinates
namespace System
variable {P : Finset ℂ} {n : ℕ} (S : System P n) (b : S.graph) {B : ModelObj}
    {f : (S.curveModel b).X → B.X} (hf : (S.curveModel b).M.RegularInCharts B.M f)

theorem image_dimension {u v : (S.curveModel b).X} (h : f u ≠ f v) :
    sdim (hf.imageClosure (whole (S.curveModel b).X)) = 1 := by
  letI := B.M.t1
  let Y := hf.imageClosure (whole (S.curveModel b).X)
  let Z := ZilberPink.point (f u)
  have hy (x) : f x ∈ (Y : Set B.X) := subset_closure ⟨x,mem_univ _,rfl⟩
  have hl : Z < Y := lt_of_le_of_ne (singleton_subset_iff.mpr (hy u)) (by
    intro he
    have hh := hy v
    rw [← he] at hh
    exact h hh.symm)
  have ht := sdim_strictMono B.smooth.1 hl
  have hz : 0 ≤ sdim Z := by unfold sdim; positivity
  have hb : sdim Y ≤ 1 := (hf.sdim_imageClosure_le _).trans_eq (S.dimension b)
  change sdim Y = 1
  omega

end System

end Equation
end
end ZilberPink.Energy.Characters
