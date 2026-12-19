import ZilberPink.CuspSymmetryCode

/-!
# Keeping the identity tensor recovers the untwisted stabilizer matrices
-/

namespace ZilberPink.Coordinates.CuspSymmetry

open Function Set Filter
open scoped Topology
noncomputable section

open Matrix Tensor Twist PeriodSymmetry JointCusp ComplexGerms
open scoped Matrix.Norms.Elementwise
variable {k d r c : ℕ} {w : ℤ} {a : Fin r → ℤ}
    {Q : Matrix (Fin r) (Fin r) ℚ} {B D : Mat r} {e : RationalChange r}

variable (N : Fin k → Mat r) (E : Fin c → RationalChange r)

def untwist (z : Vec k) (i : Fin c) : Mat r := action N (-z) * (E i).l * action N z

theorem untwist_mul (hn : Logs N) (z : Vec k) (i : Fin c) (D : Mat r) :
    untwist N E z i * (action N (-z) * D * (action N (-z)).transpose) =
      action N (-z) * ((E i).l * D) * (action N (-z)).transpose := by
  have ht : action N z * action N (-z) = 1 := by
    rw [← action_add hn.commute,add_neg_cancel,action_zero]
  simp only [untwist,mul_assoc]
  rw [← mul_assoc (action N z),ht,one_mul]

theorem untwist_eq (hn : Logs N) (hd : IsUnit D) {J : Fin k → Mat (size r 2 1 w)}
    (hj : ∀ z, rep 2 1 w (action N z) = action J z) {z u : Vec k}
    (he : ∀ i, (action J (-z)).mulVec (code w D E i) = (action J (-u)).mulVec (code w D E i)) :
    untwist N E z = untwist N E u := by
  let X := action N (-z)
  let Y := action N (-u)
  have h (i : Option (Fin c)) :
      X * ((i.elim 1 E).l * D) * X.transpose = Y * ((i.elim 1 E).l * D) * Y.transpose := by
    apply mark_injective w
    rw [← action_mark,← action_mark,hj,hj]
    exact he i
  have h₀ : X * D * X.transpose = Y * D * Y.transpose := by
    simpa only [Option.elim_none,RationalChange.one_l,one_mul] using h none
  have hx : IsUnit X := (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (action_det hn.commute _))
  have ht : IsUnit X.transpose := by rwa [isUnit_iff_isUnit_det,det_transpose,← isUnit_iff_isUnit_det]
  funext i
  apply ((hx.mul hd).mul ht).mul_right_cancel
  rw [untwist_mul _ _ hn,h₀,untwist_mul _ _ hn]
  exact h (some i)

end
end ZilberPink.Coordinates.CuspSymmetry
