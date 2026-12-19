import ZilberPink.FaceGrowthBox
import ZilberPink.FaceGrowthPartial
import ZilberPink.ComparableEndsApproach

/-!
# Exponential smallness on the largest face

Unlike the estimate of `ComparableEndsApproach`, this estimate
freezes only coordinates at maximal height. The ratio of largest
to smallest height need not be bounded.
-/

namespace ZilberPink.Coordinates.JointCusp

open Filter Matrix WeightEstimate HodgeMinors Set
open scoped Topology Matrix.Norms.Elementwise

variable {α : Type} {l : Filter α} {r k d : ℕ} {N : Fin k → Mat r}
    {z : α → Vec k} {y : α → Vec d} {t : α → ℝ} {b : α → ℝ} {R : ℝ}

structure BoxApproach (l : Filter α) (z : α → Vec k) (y : α → Vec d) (t b : α → ℝ) (R : ℝ) : Prop where
  low : Tendsto b l atTop
  transverse : Tendsto y l (𝓝 0)
  inside : ∀ᶠ i in l, Box (z i) (b i) (t i) R

noncomputable def fastest (z : Vec k) (t : ℝ) := (below z t)ᶜ

theorem Box.fastest_nonempty {z : Vec k} {b t : ℝ} (h : Box z b t R) : (fastest z t).Nonempty := by
  obtain ⟨i,hi⟩ := h.attained
  exact ⟨i,by simp [fastest,hi]⟩

noncomputable def lowerPoint (z : Vec k) (t : ℝ) := freeze (fastest z t) (down z)

private theorem down_le (z : Vec k) (i : Fin k) {t : ℝ} (ht : 0 ≤ t) (hh : t ≤ (z i).im) :
    ‖down z i‖ ≤ Real.exp (-t) := by
  rw [down,Complex.norm_exp,Real.exp_le_exp]
  simp [turn,Complex.mul_re,Complex.mul_im]
  nlinarith only [hh,ht,Real.two_le_pi]

namespace BoxApproach

variable (h : BoxApproach l z y t b R)
include h

theorem large : Tendsto t l atTop := tendsto_atTop_mono' l (h.inside.mono fun _ hi => hi.height) h.low

theorem strip : ∀ᶠ i in l, ‖z i + star (z i)‖ ≤ 2*|R| := by
  filter_upwards [h.inside] with i hi
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
  have he : (z i + star (z i)) j = ((2*(z i j).re:ℝ):ℂ) := by apply Complex.ext <;> simp [two_mul]
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact mul_le_mul_of_nonneg_left ((hi.width j).trans (le_abs_self R)) (by norm_num)

theorem down_zero : Tendsto (fun i => down (z i)) l (𝓝 0) := by
  have ht := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).comp h.low
  simp only [pow_zero,one_mul,Function.comp_def] at ht
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [h.inside,h.low.eventually (eventually_ge_atTop 0)] with i hi ht
  exact (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr fun j => down_le _ _ ht (hi.low j)

theorem lower_zero : Tendsto (fun i => lowerPoint (z i) (t i)) l (𝓝 0) := by
  have hh := h.down_zero.norm
  rw [norm_zero] at hh
  exact squeeze_zero_norm' (Eventually.of_forall fun i => norm_freeze _ _) hh

theorem gap : ∀ᶠ i in l, ‖down (z i)-lowerPoint (z i) (t i)‖ ≤ Real.exp (-t i) := by
  filter_upwards [h.large.eventually (eventually_ge_atTop 0)] with i ht
  refine (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr fun j => ?_
  rw [Pi.sub_apply,lowerPoint,freeze]
  split
  · rename_i hj
    rw [sub_zero]
    exact down_le _ _ ht (by simpa [fastest] using hj)
  simp [Real.exp_nonneg]

theorem action_size (hn : Logs N) :
    ∃ (C : ℝ) (n : ℕ), 0 ≤ C ∧ ∀ᶠ i in l, ∀ u v, ‖action N (-z i) u v‖ ≤ C * (t i)^n := by
  obtain ⟨C,n,hC,hh⟩ := action_bound hn.commute hn.nilp 1
  let A := |R|+1
  have hA : 0 ≤ A := by unfold A;positivity
  refine ⟨C*(1+A)^n,n,by positivity,?_⟩
  filter_upwards [h.inside,h.low.eventually (eventually_ge_atTop 1)] with i hi hb u v
  have ht := hb.trans hi.height
  have h₀ (j) : 1 ≤ ‖(-z i) j‖ := by
    rw [Pi.neg_apply,norm_neg]
    exact hb.trans ((hi.low j).trans (Complex.im_le_norm _))
  have h₁ : ‖z i‖ ≤ A*t i := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => (hi.norm_le (zero_le_one.trans hb) j).trans ?_
    unfold A
    nlinarith only [le_mul_of_one_le_right (abs_nonneg R) ht,le_abs_self R]
  have hb := hh _ h₀ u v
  rw [mul_one,norm_neg] at hb
  refine hb.trans ?_
  rw [mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith only [ht,h₁]) _) hC

theorem action_small (hn : Logs N) {v : α → Vec r} {D : ℝ} {m : ℕ}
    (hv : ∀ᶠ i in l, ‖v i‖ ≤ D * (t i)^m) :
    Tendsto (fun i => ‖down (z i)-lowerPoint (z i) (t i)‖ * ‖(action N (-z i)).mulVec (v i)‖) l (𝓝 0) := by
  obtain ⟨C,n,hC,ha⟩ := h.action_size hn
  have ht := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (n+m)).comp h.large).const_mul ((r:ℝ)*C*|D|)
  rw [mul_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ ht
  filter_upwards [ha,hv,h.gap,h.large.eventually (eventually_ge_atTop 0)] with i ha hv hd hi
  have he : ‖(action N (-z i)).mulVec (v i)‖ ≤ (r:ℝ) * (C * (t i)^n * (|D| * (t i)^m)) := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
    unfold mulVec dotProduct
    refine (norm_sum_le ..).trans ?_
    calc
      _ ≤ ∑ _ : Fin r, C * (t i)^n * (|D| * (t i)^m) := Finset.sum_le_sum fun b _ => by
        rw [norm_mul]
        refine mul_le_mul (ha _ _) ((norm_le_pi_norm _ _).trans (hv.trans ?_)) (norm_nonneg _) (by positivity)
        exact mul_le_mul_of_nonneg_right (le_abs_self D) (by positivity)
      _ = _ := by simp
  refine (mul_le_mul hd he (norm_nonneg _) (by positivity)).trans_eq ?_
  simp only [Function.comp_apply,pow_add]
  ring

end BoxApproach
end ZilberPink.Coordinates.JointCusp
