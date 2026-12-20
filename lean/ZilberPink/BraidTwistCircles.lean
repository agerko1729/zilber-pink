import ZilberPink.BraidTwistPlane

/-! Two circles through the mark and their images in the upper and lower Legendre half planes. -/

namespace ZilberPink.BraidTwist

open Set Function Matrix Coordinates Module
noncomputable section

open AffineLine PathCover Energy.Characters Legendre Filter unitInterval
open scoped Topology

def spin (t : ℝ) := Complex.exp ((2*Real.pi*t:ℝ) * Complex.I)

@[simp] theorem norm_spin (t : ℝ) : ‖spin t‖ = 1 := by simp [spin,Complex.norm_exp]
@[simp] theorem spin_zero : spin 0 = 1 := by simp [spin]
@[simp] theorem spin_one : spin 1 = 1 := by simp [spin,Complex.exp_two_pi_mul_I]
theorem spin_half : spin (1/2) = -1 := by
  rw [spin,show 2*Real.pi*(1/2) = Real.pi by ring,Complex.exp_pi_mul_I]

theorem spin_add (t s : ℝ) : spin (t+s) = spin t * spin s := by
  simp only [spin,mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]

def c (b : Bool) : ℝ := if b then 5/8 else 0

def arc (b : Bool) (t : ℝ) : ℂ := c b + (↑(1-c b):ℂ) * spin t

theorem c_range (b) : 0 ≤ c b ∧ c b < 1 := by cases b <;> norm_num [c]

@[simp] theorem arc_zero (b) : arc b 0 = 1 := by simp [arc]
@[simp] theorem arc_one (b) : arc b 1 = 1 := by simp [arc]
theorem arc_half (b) : arc b (1/2) = if b then 1/4 else -1 := by
  rw [arc,spin_half]
  cases b <;> norm_num [c]

theorem arc_norm (b t) : ‖arc b t‖ ≤ 1 := by
  unfold arc
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_spin,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (c_range b).1,abs_of_pos (sub_pos.mpr (c_range b).2)]
  linarith

theorem arc_im (b t) : (arc b t).im = (1-c b) * Real.sin (2*Real.pi*t) := by
  simp only [arc,spin,Complex.add_im,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,
    zero_mul,add_zero,zero_add,Complex.exp_ofReal_mul_I_im]

theorem upper (b : Bool) {t : ℝ} (h : 0 < t) (ht : t < 1/2) : 0 < (param (arc b t)).im := by
  rw [param_im,arc_im]
  refine mul_pos (mul_pos (sub_pos.mpr (c_range b).2) (Real.sin_pos_of_pos_of_lt_pi ?_ ?_))
    (pos_factor (arc_norm b t))
  · positivity
  nlinarith only [ht,Real.pi_pos]

theorem lower (b : Bool) {t : ℝ} (h : 1/2 < t) (ht : t < 1) : (param (arc b t)).im < 0 := by
  have hs : Real.sin (2*Real.pi*t) < 0 := by
    rw [show 2*Real.pi*t = (2*Real.pi*t - Real.pi) + Real.pi by ring,Real.sin_add_pi,neg_neg_iff_pos]
    apply Real.sin_pos_of_pos_of_lt_pi <;> nlinarith only [h,ht,Real.pi_pos]
  rw [param_im,arc_im]
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sub_pos.mpr (c_range b).2) hs)
    (pos_factor (arc_norm b t))

theorem nonreal_arc (b : Bool) {t : ℝ} (h : 0 < t) (ht : t < 1) (he : t ≠ 1/2) :
    (param (arc b t)).im ≠ 0 := by
  rcases he.lt_or_gt with h' | h'
  · exact (upper b h h').ne'
  exact (lower b h' ht).ne

theorem arc_off (b) (t : I) : arc b t.val ∉ sites := by
  by_cases h : t.val = 0
  · rw [h,arc_zero];exact base.property
  by_cases ht : t.val = 1
  · rw [ht,arc_one];exact base.property
  by_cases he : t.val = 1/2
  · rw [he,arc_half]
    cases b <;> norm_num [sites]
  apply (off _).mpr
  have hu := nonreal_arc b (lt_of_le_of_ne t.2.1 (Ne.symm h)) (lt_of_le_of_ne t.2.2 ht) he
  simp only [twice,Finset.mem_insert,Finset.mem_singleton,not_or]
  exact ⟨fun h' => hu (by rw [h'];rfl),fun h' => hu (by rw [h'];rfl)⟩

def circle (b : Bool) : Path base base where
  toFun t := ⟨arc b t.val,arc_off b t⟩
  continuous_toFun := (show Continuous (fun t : I => arc b t.val) by unfold arc spin; fun_prop).subtype_mk _
  source' := Subtype.ext (arc_zero b)
  target' := Subtype.ext (arc_one b)

@[simp] theorem circle_val (b) (t : I) : (circle b t).val = arc b t.val := rfl

end
end ZilberPink.BraidTwist
