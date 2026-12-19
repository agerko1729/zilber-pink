import ZilberPink.MotionBounds

/-!
# A scale for comparing any pair of punctures with the evaluation point
-/

namespace ZilberPink.Energy.Motion

open Function Set Filter
open scoped Topology
noncomputable section

variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] (p : ι ↪ ℂ)

abbrev Pair (ι : Type*) := {a : ι × ι // a.1 ≠ a.2}

def length (a : Pair ι) := dist (p a.1.1) (p a.1.2)
def total (a : Pair ι) (x : ℂ) := sq p a.1.1 x + sq p a.1.2 x
def penalty (a : Pair ι) (x : ℂ) := total p a x / (length p a * radius p x)
def factor (a : Pair ι) (x : ℂ) := length p a ^ 2 * radiusSq p x / total p a x ^ 2

omit [Nonempty ι] [Fintype ι] [DecidableEq ι] in
theorem length_pos (a : Pair ι) : 0 < length p a := dist_pos.mpr (p.injective.ne a.2)

omit [Nonempty ι] [Fintype ι] [DecidableEq ι] in
theorem length_le (a : Pair ι) (x : ℂ) : length p a ≤ ‖x-p a.1.1‖ + ‖x-p a.1.2‖ := by
  simpa only [length,dist_eq_norm,norm_sub_rev (p a.1.1) x] using dist_triangle (p a.1.1) x (p a.1.2)

omit [Nonempty ι] [Fintype ι] [DecidableEq ι] in
theorem total_pos (a : Pair ι) (x : ℂ) : 0 < total p a x := by
  have h := (length_pos p a).trans_le (length_le p a x)
  unfold total sq
  nlinarith only [sq_pos_of_pos h,sq_nonneg (‖x-p a.1.1‖ - ‖x-p a.1.2‖)]

theorem smooth_factor (a : Pair ι) : ContDiff ℝ 1 (factor p a) :=
  (contDiff_const.mul (smooth_radiusSq p)).div (((smooth_sq p _).add (smooth_sq p _)).pow 2)
    (fun x => pow_ne_zero _ (total_pos p a x).ne')

variable (a : Pair ι) {x : ℂ} (hx : x ∉ range p)
include hx

theorem penalty_mul : penalty p a x * (length p a * radius p x) = total p a x :=
  div_mul_cancel₀ _ (mul_pos (length_pos p a) (radius_pos p hx)).ne'

theorem one_le_penalty : 1 ≤ penalty p a x := by
  apply (le_div_iff₀ (mul_pos (length_pos p a) (radius_pos p hx))).mpr
  have h (i : ι) := mul_le_mul_of_nonneg_left (radius_le p i x) (norm_nonneg (x-p i))
  unfold total sq
  nlinarith only [h a.1.1,h a.1.2,mul_le_mul_of_nonneg_right (length_le p a x) (radius_pos p hx).le]

omit hx in
theorem factor_repr : factor p a x = (penalty p a x ^ 2)⁻¹ := by
  rw [factor,penalty,div_pow,inv_div,mul_pow,pow_radius]

theorem factor_rel : Rel x (6 / radius p x) (factor p a) := by
  have h : Rel x (2 / radius p x) (total p a) := (sq_rel p hx _).add (sq_rel p hx _)
  have hf := (Rel.const (sq_nonneg (length p a))).mul (radius_rel p hx)
  have hg := hf.mul ((h.mul h).inv (mul_self_ne_zero.mpr (total_pos p a x).ne'))
  rw [show 0+2/radius p x+(2/radius p x+2/radius p x) = 6/radius p x by ring] at hg
  exact hg.congr (.of_forall fun z => by simp only [factor,div_eq_mul_inv,pow_two])

end
end ZilberPink.Energy.Motion
