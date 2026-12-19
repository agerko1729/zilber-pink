import ZilberPink.RiemannDescentMoments
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Invariant coordinates separate points of the original cover
-/

namespace ZilberPink.RiemannCover

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover Energy
namespace Model

variable {P : Finset ℂ} {z : punctured P} {n : ℕ} {M : Model P n}

namespace Label

variable [PathConnectedSpace M.Ω] {u : M.layer z} {hM : M.HasConjugates} (L : Label u hM)

theorem separates {x y : M.Ω} (he : ∀ j k, L.moment j k x = L.moment j k y) : x = y := by
  obtain ⟨i,hi⟩ := L.hits 1
  let A := (Matrix.vandermonde L.node).transpose
  have hA : A.det ≠ 0 := by
    rw [Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr L.inj
  have hv : Injective A.mulVec :=
    Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hA))
  apply M.F.pos_inj
  funext j
  let f (u' : M.Ω) (t : Fin L.d) := twist u hM (L.r t) (original j) u'
  have h : f x = f y := hv (funext fun k => he j k)
  have h' := congrFun h i
  change twist u hM _ _ x = twist u hM _ _ y at h'
  rw [L.fixes _ hi j] at h'
  exact h'

def coordinates : M.S.CoordinatesOn ((n+1)*L.d) where
  v x i := L.moment (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 x
  controlled _ := L.controlled _ _
  separates _ _ _ h := L.separates (fun j k => by
    simpa using congrFun h (finProdFinEquiv (j,k)))

theorem pos_invariant (g : loopStabilizer u) (x : M.Ω) :
    g.val.val ∘ L.coordinates.pos (back u hM g x) = L.coordinates.pos x := by
  funext i
  cases i using Fin.cases with
  | zero => exact congrFun (twist_zero u hM g) x
  | succ i => exact congrFun (L.invariant g _ _) x

theorem pos_back (g : loopStabilizer u) (x : M.Ω) :
    L.coordinates.pos (back u hM g⁻¹ x) = g.val.val ∘ L.coordinates.pos x := by
  have h := (L.pos_invariant g (back u hM g⁻¹ x)).symm
  rwa [← back_mul,inv_mul_cancel,back_one] at h

end Label

end Model

end
end ZilberPink.RiemannCover
