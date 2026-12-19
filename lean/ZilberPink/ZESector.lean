import ZilberPink.ZEData

/-!
# Sectors and overlap components

Two sectors of opening three quarters of a turn cover
the punctured plane. Their intersection consists of
two sectors around the imaginary axis.
-/

namespace ZilberPink.Energy.Hermitian.EndAngle

open Set

def sector (s : ℝ) : Set ℂ := {z | 0 < s * z.re + |z.im|}

def lobe (s : ℝ) : Set ℂ := {z | |z.re| < s * z.im}

theorem sectors {z : ℂ} (h : z ≠ 0) : z ∈ sector 1 ∨ z ∈ sector (-1) := by
  simp only [sector,mem_setOf_eq,one_mul,neg_one_mul]
  by_contra! hh
  have he : z.re = 0 := by linarith [abs_nonneg z.im]
  have hi : z.im = 0 := abs_eq_zero.mp (by linarith [abs_nonneg z.im])
  exact h (Complex.ext he hi)

theorem overlaps : sector 1 ∩ sector (-1) = lobe 1 ∪ lobe (-1) := by
  ext z
  simp only [mem_inter_iff,mem_union,sector,lobe,mem_setOf_eq,one_mul,neg_one_mul]
  rw [← lt_abs,abs_lt]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

structure Radial (K : Set ℂ) : Prop where
  isOpen : IsOpen K
  nonzero : 0 ∉ K
  smul : ∀ (t : ℝ), 0 < t → ∀ z, t • z ∈ K ↔ z ∈ K
  center : ∀ R : ℝ, 0 < R → ∃ w ∈ K, ‖w‖ < R ∧ StarConvex ℝ w K

private theorem sum_pos {u v a b : ℝ} (hu : 0 < u) (hv : 0 < v)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b=1) : 0 < a*u + b*v := by
  rcases ha.eq_or_lt with he | ha'
  · have he' : b = 1 := by linarith
    simpa [← he,he'] using hv
  exact add_pos_of_pos_of_nonneg (mul_pos ha' hu) (mul_nonneg hb hv.le)

theorem star_sector {s : ℝ} {w : ℂ} (hu : 0 < s * w.re) (hz : w.im = 0) :
    StarConvex ℝ w (sector s) := by
  intro z hv a b ha hb hab
  change 0 < s*z.re + |z.im| at hv
  have h := sum_pos hu hv ha hb hab
  change 0 < s*(a • w + b • z).re + |(a • w + b • z).im|
  simp only [Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,smul_eq_mul,hz,
    mul_zero,zero_add,abs_mul,abs_of_nonneg hb]
  nlinarith only [h]

theorem star_lobe {s : ℝ} {w : ℂ} (hu : 0 < s * w.im) (hz : w.re = 0) :
    StarConvex ℝ w (lobe s) := by
  intro z hv a b ha hb hab
  change |z.re| < s*z.im at hv
  have h := sum_pos hu (sub_pos.mpr hv) ha hb hab
  change |(a • w + b • z).re| < s*(a • w + b • z).im
  simp only [Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,smul_eq_mul,hz,
    mul_zero,zero_add,abs_mul,abs_of_nonneg hb]
  nlinarith only [h]

theorem radial_sector {s : ℝ} (hs : s = 1 ∨ s = -1) : Radial (sector s) where
  isOpen := isOpen_lt continuous_const ((continuous_const.mul Complex.continuous_re).add Complex.continuous_im.abs)
  nonzero := by simp [sector]
  smul t ht z := by
    simp only [sector,mem_setOf_eq,Complex.smul_re,Complex.smul_im,smul_eq_mul,abs_mul,abs_of_pos ht]
    rw [mul_left_comm s,← mul_add,mul_pos_iff_of_pos_left ht]
  center R hr := by
    let w : ℂ := (s * (R/2) : ℝ)
    have he : 0 < s * w.re := by rcases hs with rfl | rfl <;> simp [w,hr]
    have hi : w.im = 0 := Complex.ofReal_im _
    have hn : ‖w‖ < R := by
      rw [show w = ((s * (R/2) : ℝ) : ℂ) from rfl,Complex.norm_real,Real.norm_eq_abs,abs_mul,
        abs_of_pos (half_pos hr)]
      rcases hs with rfl | rfl <;> simpa using half_lt_self hr
    exact ⟨w,by simpa [sector,hi] using he,hn,star_sector he hi⟩

theorem radial_lobe {s : ℝ} (hs : s = 1 ∨ s = -1) : Radial (lobe s) where
  isOpen := isOpen_lt Complex.continuous_re.abs (continuous_const.mul Complex.continuous_im)
  nonzero := by simp [lobe]
  smul t ht z := by
    simp only [lobe,mem_setOf_eq,Complex.smul_re,Complex.smul_im,smul_eq_mul,abs_mul,abs_of_pos ht]
    rw [mul_left_comm s,mul_lt_mul_iff_right₀ ht]
  center R hr := by
    let w := (s * (R/2)) • Complex.I
    have he : 0 < s * w.im := by rcases hs with rfl | rfl <;> simp [w,hr]
    have hi : w.re = 0 := by simp [w]
    have hn : ‖w‖ < R := by
      rw [show w = (s * (R/2)) • Complex.I from rfl,norm_smul,Complex.norm_I,mul_one,Real.norm_eq_abs,
        abs_mul,abs_of_pos (half_pos hr)]
      rcases hs with rfl | rfl <;> simpa using half_lt_self hr
    exact ⟨w,by simpa [lobe,hi] using he,hn,star_lobe he hi⟩

end ZilberPink.Energy.Hermitian.EndAngle
