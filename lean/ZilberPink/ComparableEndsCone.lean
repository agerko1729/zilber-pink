import ZilberPink.ComparableEndsTube
import ZilberPink.JointCuspRay

/-! # Uniform Hodge metric comparison at comparable imaginary parts -/

namespace ZilberPink.Coordinates.JointCusp

open Set Filter DiskMetric
open scoped Topology

variable {k d r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {H : Vec k × Vec d → Mat r} {T : Fin k → Mat r} {A t : ℝ}

def sector (k d : ℕ) (A t : ℝ) : Set (Vec k × Vec d) :=
  {x | ‖x.2‖ ≤ 1/2 ∧ ∀ i, t ≤ (x.1 i).im ∧ ‖x.1 i‖ ≤ A*t}

theorem sector_mem {x : Vec k × Vec d} (ht : 0 < t) (hx : x ∈ sector k d A t) :
    x ∈ region k d := ⟨fun i => ht.trans_le (hx.2 i).1,mem_ball_zero_iff.mpr (hx.1.trans_lt (by norm_num))⟩

private theorem move {x v : Vec k × Vec d} (ht : 0 < t) (hx : x ∈ sector k d A t)
    (hv : ‖v.2‖ ≤ 1) (hv' : ∀ i, ‖v.1 i‖ ≤ 2*A*t)
    {z : ℂ} (hz : ‖z‖ ≤ 1/4) (hz' : ‖z‖*A ≤ 1/4) : x + z • v ∈ region k d := by
  constructor
  · intro i
    have h₁ : ‖z * v.1 i‖ ≤ t/2 := by
      rw [norm_mul]
      refine (mul_le_mul_of_nonneg_left (hv' i) (norm_nonneg _)).trans ?_
      nlinarith only [mul_le_mul_of_nonneg_right hz' ht.le]
    change 0 < (x.1 i).im + (z * v.1 i).im
    linarith only [ht,(hx.2 i).1,h₁,neg_le_of_abs_le (Complex.abs_im_le_norm (z * v.1 i))]
  apply mem_ball_zero_iff.mpr
  refine (norm_add_le x.2 (z • v.2)).trans_lt ?_
  rw [norm_smul]
  linarith only [hx.1,mul_le_mul hz hv (norm_nonneg _) (by norm_num : (0:ℝ)≤1/4)]

theorem Pencils.compare_sector (h : Pencils w a Q H T) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → ∀ x ∈ sector k d A t, ∀ y ∈ sector k d A t,
      ∀ v, star v = v → sq w a Q (H y) v ≤ C * sq w a Q (H x) v := by
  let ε := min (1/4) ((1/4)/A)
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  obtain ⟨C,hC,hb⟩ := h.compare_tube hε
  refine ⟨C,hC,fun t ht x hx y hy => hb x y ?_⟩
  intro z hz
  have hv : ‖(y-x).2‖ ≤ 1 := by
    refine (norm_sub_le y.2 x.2).trans ?_
    linarith only [hx.1,hy.1]
  have hv' (i) : ‖(y-x).1 i‖ ≤ 2*A*t := by
    refine (norm_sub_le (y.1 i) (x.1 i)).trans ?_
    linarith only [(hx.2 i).2,(hy.2 i).2]
  obtain ⟨hu,hv''⟩ := le_min_iff.mp hz
  exact ⟨move ht hx hv hv' hu ((le_div_iff₀ hA).mp hv''),move ht hy hv hv' hu ((le_div_iff₀ hA).mp hv'')⟩

theorem ray_sector {m : Fin k → ℕ} (hm : ∀ i, 0 < m i) (ha : ∀ i, (m i:ℝ) ≤ A) (ht : 0 ≤ t) :
    (((t:ℂ)*Complex.I) • index m,(0:Vec d)) ∈ sector k d A t := by
  refine ⟨by simp,fun i => ?_⟩
  change t ≤ ((t:ℂ)*Complex.I*(m i:ℂ)).im ∧ ‖(t:ℂ)*Complex.I*(m i:ℂ)‖ ≤ A*t
  have h₁ : 1 ≤ (m i:ℝ) := by exact_mod_cast hm i
  simp [Complex.mul_im,Complex.mul_re,abs_of_nonneg ht]
  exact ⟨le_mul_of_one_le_right ht h₁,(mul_le_mul_of_nonneg_left (ha i) ht).trans_eq (mul_comm ..)⟩

end ZilberPink.Coordinates.JointCusp
