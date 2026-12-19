import ZilberPink.ComparableEndsCone
import ZilberPink.JointCuspSize

/-! # Vanishing of polynomial growth times a parameter at comparable heights -/

namespace ZilberPink.Coordinates.JointCusp

open Filter Matrix WeightEstimate HodgeMinors Set
open scoped Topology Matrix.Norms.Elementwise

variable {α : Type} {l : Filter α} {r k d : ℕ} {N : Fin k → Mat r}
    {z : α → Vec k} {y : α → Vec d} {t : α → ℝ} {A R : ℝ}

structure Approach (l : Filter α) (z : α → Vec k) (y : α → Vec d) (t : α → ℝ) (A R : ℝ) : Prop where
  coef : 0 ≤ A
  large : Tendsto t l atTop
  transverse : Tendsto y l (𝓝 0)
  inside : ∀ᶠ i in l, (z i,y i) ∈ sector k d A (t i)
  strip : ∀ᶠ i in l, ‖z i + star (z i)‖ ≤ R

namespace Approach

variable (h : Approach l z y t A R)
include h

theorem down_bound : ∀ᶠ i in l, ‖down (z i)‖ ≤ Real.exp (-t i) := by
  filter_upwards [h.inside,h.large.eventually (eventually_ge_atTop 0)] with i hi ht
  refine (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr fun j => ?_
  rw [down,Complex.norm_exp,Real.exp_le_exp]
  simp [turn,Complex.mul_re,Complex.mul_im]
  have hh : t i ≤ (z i j).im := (hi.2 j).1
  nlinarith only [hh,ht,Real.two_le_pi]

theorem down_zero : Tendsto (fun i => down (z i)) l (𝓝 0) :=
  squeeze_zero_norm' h.down_bound (by simpa only [pow_zero,one_mul,Function.comp_def] using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).comp h.large)

theorem action_size (hn : Logs N) :
    ∃ (C : ℝ) (n : ℕ), 0 ≤ C ∧ ∀ᶠ i in l, ∀ u v, ‖action N (-z i) u v‖ ≤ C * (t i)^n := by
  obtain ⟨C,n,hC,hh⟩ := action_bound hn.commute hn.nilp 1
  have hA : 0 ≤ A := h.coef
  refine ⟨C*(1+A)^n,n,by positivity,?_⟩
  filter_upwards [h.inside,h.large.eventually (eventually_ge_atTop 1)] with i hi ht u v
  have h₀ (j) : 1 ≤ ‖(-z i) j‖ := by
    rw [Pi.neg_apply,norm_neg]
    exact ht.trans ((hi.2 j).1.trans (Complex.im_le_norm _))
  have h₁ : ‖z i‖ ≤ A*t i := (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => (hi.2 j).2
  have hb := hh _ h₀ u v
  rw [mul_one,norm_neg] at hb
  refine hb.trans ?_
  rw [mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith only [ht,h₁]) _) hC

theorem action_small (hn : Logs N) {v : α → Vec r} {D : ℝ} {m : ℕ}
    (hv : ∀ᶠ i in l, ‖v i‖ ≤ D * (t i)^m) :
    Tendsto (fun i => ‖down (z i)‖ * ‖(action N (-z i)).mulVec (v i)‖) l (𝓝 0) := by
  obtain ⟨C,n,hC,ha⟩ := h.action_size hn
  have ht := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (n+m)).comp h.large).const_mul ((r:ℝ)*C*|D|)
  rw [mul_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ ht
  filter_upwards [ha,hv,h.down_bound,h.large.eventually (eventually_ge_atTop 0)] with i ha hv hd hi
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

end Approach
end ZilberPink.Coordinates.JointCusp
