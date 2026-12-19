import ZilberPink.VolumeSupport
import ZilberPink.RelativePositiveDrop

/-!
# Matching the finite differences of the Stieltjes law and the volume gain
-/

namespace ZilberPink.Transport

open Function Set Filter
open scoped Topology
noncomputable section

namespace Volume

variable {X : Type*} [Lattice X] (V : Volume X)

open MeasureTheory
variable (a b : X)

def error (x : ℝ) := (V.law a b).test false x - V.F a b x

theorem law_upper (x : ℝ) : (V.law a b).μ.real (Ioi x) = V.tail a b x := by
  change (V.measure a b (Ioi x)).toReal = _
  rw [V.measure_upper,ENNReal.toReal_ofReal (V.tail_range a b x).1]

theorem error_step (x : ℝ) (n : ℕ) :
    |V.error a b x - V.error a b (x+step n)| ≤ (V.tail a b x - V.tail a b (x+step n)) * step n := by
  have hs := (step_pos n).le
  have he := (V.law a b).test_drop (le_add_of_nonneg_right (a := x) hs)
  rw [V.law_upper,V.law_upper,add_sub_cancel_left] at he
  have hp := mul_le_mul_of_nonneg_right (V.le_tail a b x n) hs
  have hq := mul_le_mul_of_nonneg_right (V.tail_next a b x n) hs
  rw [V.slopeTail_mul] at hp hq
  unfold error
  rw [abs_le]
  constructor <;> linarith only [he.1,he.2,hp,hq]

theorem error_grid (x : ℝ) (n m : ℕ) :
    |V.error a b x - V.error a b (x+m*step n)| ≤ (V.tail a b x - V.tail a b (x+m*step n)) * step n := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]
    exact (abs_sub_le _ (V.error a b (x+m*step n)) _).trans
      ((add_le_add ih (V.error_step a b _ n)).trans_eq (by ring))

theorem error_zero {s : ℝ} (h : b ≤ V.sh s a) : V.error a b s = 0 := by
  rw [error,V.F_zero h,sub_zero]
  apply integral_eq_zero_of_ae
  exact (V.ae_le a b h).mono fun _ hx => max_eq_right (sub_nonpos.mpr hx)

end Volume

end
end ZilberPink.Transport
