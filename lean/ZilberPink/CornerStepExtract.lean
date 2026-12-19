import ZilberPink.CornerStepColumns
import ZilberPink.StepFrameRows
import ZilberPink.StepFrameTransport

/-! # Extracting two independently scaled blocks from a moving frame -/

namespace ZilberPink.Coordinates.JointCusp.Corner

open Matrix Module StepFrame
noncomputable section

variable {r : ℕ} {w p : ℤ} {a : Fin r → ℤ} {B : Mat r}
    (P : Pick a p B) (Q : Pick a (w+1-p) B) (τ : Equiv.Perm (Fin r))
    (b : Basis (Fin r) ℂ (Vec r)) (s : Fin r → ℝ)

def extract (M : Mat r) : Mat r := fun i j =>
  if p ≤ a i then transfer b P.c s M (P.e i) j else star (transfer b Q.c s M (Q.e (τ i)) j)

theorem change_star (hr : ∀ i, star (b i) = b i) (v : Vec r) :
    (change b s).mulVec (star v) = star ((change b s).mulVec v) := by
  funext i
  rw [Pi.star_apply,change_apply,change_apply,star_mul',Tower.real_coord hr]
  simp

theorem extract_lower (hr : ∀ i, star (b i) = b i) (hs : ∀ i, 0 < s i) {M A : Mat r} (he : M*A = 1)
    (v : Vec r) (i : Fin r) (hi : ¬p ≤ a i) :
    (extract P Q τ b s M).mulVec ((change b s).mulVec (star (A.mulVec v))) i =
      Real.sqrt (s (Q.e (τ i))) * star (Q.c.coord (Q.e (τ i)) v) := by
  have hh : transfer b Q.c s M * change b s * A = change Q.c s := by
    rw [transfer,mul_assoc _ _ (change b s),nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (change_det b s hs)),mul_one,mul_assoc,he,mul_one]
  rw [change_star b s hr]
  calc
    _ = star ((transfer b Q.c s M).mulVec ((change b s).mulVec (A.mulVec v)) (Q.e (τ i))) := by
      simp only [mulVec,dotProduct,extract,if_neg hi,Pi.star_apply,star_sum,star_mul']
    _ = _ := by rw [mulVec_mulVec,mulVec_mulVec,hh,change_apply,star_mul'];simp

theorem extract_rows (hr : ∀ i, star (b i) = b i) (hs : ∀ i, 0 < s i) {M A : Mat r} (he : M*A = 1)
    (L : Mat r) : rows a p id (extract P Q τ b s M * (change b s * matrix a τ p (A*L))) =
      diagonal (fun i => (Real.sqrt (chosen P Q τ s s i):ℂ)) * mixed P Q τ L := by
  have hh : transfer b P.c s M * change b s * A = change P.c s := by
    rw [transfer,mul_assoc _ _ (change b s),nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (change_det b s hs)),mul_one,mul_assoc,he,mul_one]
  ext i j
  rw [diagonal_mul]
  by_cases hi : p ≤ a i <;> by_cases hj : p ≤ a j
  · simp only [rows,id_eq,mixed,chosen,hi,hj,iff_self,if_true]
    have ht : (matrix a τ p (A*L)).col j = A.mulVec (L.col j) := by funext k;exact if_pos hj
    change (extract P Q τ b s M).mulVec ((change b s).mulVec ((matrix a τ p (A*L)).col j)) i = _
    rw [ht,← change_apply,← hh,← mulVec_mulVec,← mulVec_mulVec]
    simp only [mulVec,dotProduct,extract,if_pos hi]
  · simp [rows,mixed,hi,hj]
  · simp [rows,mixed,hi,hj]
  simp only [rows,id_eq,mixed,chosen,hi,hj,iff_self,if_true,if_false]
  have ht : (matrix a τ p (A*L)).col j = star (A.mulVec (L.col (τ j))) := by funext k;exact if_neg hj
  change (extract P Q τ b s M).mulVec ((change b s).mulVec ((matrix a τ p (A*L)).col j)) i = _
  rw [ht,extract_lower _ _ _ _ _ hr hs he _ _ hi]

end
end ZilberPink.Coordinates.JointCusp.Corner
