import ZilberPink.PeriodSymmetryWord
import ZilberPink.TwistBalanced
import ZilberPink.CuspEquationsCounts

/-!
# The projected bilinear tensor records the whole matrix
-/

namespace ZilberPink.Coordinates.CuspSymmetry

open Function Set Filter
open scoped Topology
noncomputable section

open Matrix Tensor Twist PeriodSymmetry JointCusp ComplexGerms
open scoped Matrix.Norms.Elementwise
variable {k d r c : ℕ} {w : ℤ} {a : Fin r → ℤ}
    {Q : Matrix (Fin r) (Fin r) ℚ} {B D : Mat r} {e : RationalChange r}

def mark (w : ℤ) (M : Mat r) : Vec (size r 2 1 w) :=
  proj 2 1 w (bilinearWord (fun _ => M))

theorem supported_mark (w : ℤ) (M : Mat r) : Supported w (bilinearWord (fun _ => M)) := by
  intro s hs
  rw [degree_of_bilinearWord hs]
  omega

theorem mark_injective (w : ℤ) : Injective (mark (r := r) w) := by
  intro M N h
  have hh := proj_inj (supported_mark w M) (supported_mark w N) h
  exact congrFun (bilinearWord_injective hh) (fun _ => none)

theorem action_mark (w : ℤ) (T M : Mat r) :
    (rep 2 1 w T).mulVec (mark w M) = mark w (T * M * T.transpose) := by
  rw [mark,rep_mulVec,bilinearWord_mulVec]
  rfl

def code (w : ℤ) (D : Mat r) (E : Fin c → RationalChange r) (j : Option (Fin c)) :
    Vec (size r 2 1 w) := mark w ((j.elim 1 E).l * D)

end
end ZilberPink.Coordinates.CuspSymmetry
