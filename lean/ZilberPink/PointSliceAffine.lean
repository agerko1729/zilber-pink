import ZilberPink.PointSliceCoordinates
import ZilberPink.AffinePrincipalDimension

/-!
# The coordinate slices of an affine hypersurface complement
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace AffinePrincipal

open PrimeChart MvPolynomial
variable {d : ℕ} (p : Pol d)

variable (hp : p ≠ 0)

def sliceCoord (i : Fin d) (x : (obj p hp).X) : GenericSlice.Line :=
  AffineLine.of ((back p x).val i) (by simp)

theorem sliceCoord_regular (i : Fin d) :
    (obj p hp).M.RegularInCharts (AffineLine.model ∅) (sliceCoord p hp i) := by
  intro x
  refine ⟨univ,(0 : Fin (d+1)),0,![1,X i.succ],fun _ => 1,isOpen_univ,mem_univ _,fun y _ =>
    ⟨nonzero p y,one_ne_zero,fun k => ?_⟩⟩
  rw [AffineLine.chart_zero]
  fin_cases k
  · simp
  · change MvPolynomial.eval ((model p).chart 0 y) 1 ≠ 0 ∧
      (model p).chart 0 y i.succ = MvPolynomial.eval ((model p).chart 0 y) (X i.succ) /
        MvPolynomial.eval ((model p).chart 0 y) 1
    simp

theorem sliceCoord_separates (x y : (obj p hp).X)
    (h : ∀ i, sliceCoord p hp i x = sliceCoord p hp i y) : x = y := by
  have he : back p x = back p y := Subtype.ext (funext fun i => congrArg AffineLine.coord (h i))
  exact (into_back p x).symm.trans ((congrArg (into p) he).trans (into_back p y))

end AffinePrincipal
end
end ZilberPink.Coordinates
