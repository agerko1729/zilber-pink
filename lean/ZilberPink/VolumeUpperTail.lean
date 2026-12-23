import ZilberPink.VolumeThreshold
import ZilberPink.VolumeIntegral

/-!
# The strict upper-tail function prescribed by shifted volumes
-/

/-!
## Decreasing increments from adjoining a shifted lattice
-/

namespace ZilberPink.Transport

open Function Set Filter
open scoped Topology
noncomputable section

namespace Volume

variable {X : Type*} [Lattice X] (V : Volume X)

theorem F_join (a b : X) (s t : ℝ) : V.F a b (s+t) = V.gain (V.sh s a) (V.sh (-t) b) := by
  rw [← V.gain_shift _ _ t,V.add,V.add,add_neg_cancel,V.zero,add_comm]
  rfl

/-- The gain from enlarging the second argument is decreasing in
    the first argument. This gives convexity on every uniform mesh. -/
theorem F_drop (a b : X) {t : ℝ} (ht : 0 ≤ t) :
    Antitone (fun s => V.F a b s - V.F a b (s+t)) := by
  intro x y hxy
  have hd : V.sh (-t) b ≤ b := (V.order b (neg_nonpos.mpr ht)).trans_eq (V.zero b)
  have h := V.increment (sup_le_sup_right (V.order a hxy) (V.sh (-t) b)) b
  rw [sup_assoc,sup_assoc,sup_eq_right.mpr hd] at h
  change V.F a b y - V.F a b (y+t) ≤ V.F a b x - V.F a b (x+t)
  rw [V.F_join,V.F_join]
  unfold F gain
  linarith only [h]

/-- Far on the left the function has slope minus one. -/
theorem F_low {a b : X} {s : ℝ} (h : a ≤ V.sh (-s) b) : V.F a b s = V.v b-V.v a-s := by
  have he := V.F_reverse a b s
  rwa [V.F_zero h,sub_zero] at he

def step (n : ℕ) := (1/2:ℝ)^n

theorem step_pos (n : ℕ) : 0 < step n := by unfold step; positivity

theorem step_half (n : ℕ) : 2 * step (n+1) = step n := by unfold step; rw [pow_succ]; ring

theorem step_le_one (n : ℕ) : step n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)

def slopeTail (a b : X) (n : ℕ) (s : ℝ) := (V.F a b s - V.F a b (s+step n)) / step n

theorem slopeTail_anti (a b : X) (n : ℕ) : Antitone (V.slopeTail a b n) :=
  fun _ _ h => div_le_div_of_nonneg_right (V.F_drop a b (step_pos n).le h) (step_pos n).le

theorem slopeTail_range (a b : X) (n : ℕ) (s : ℝ) : V.slopeTail a b n s ∈ Icc 0 1 := by
  have h := le_add_of_nonneg_right (a := s) (step_pos n).le
  refine ⟨div_nonneg (sub_nonneg.mpr (V.F_anti a b h)) (step_pos n).le, (div_le_one (step_pos n)).mpr ?_⟩
  linarith only [V.F_diff a b h]

end Volume

end
end ZilberPink.Transport

/-!
## Increasing right slopes and decreasing left slopes on dyadic scales
-/

namespace ZilberPink.Transport

open Function Set Filter
open scoped Topology
noncomputable section

namespace Volume

variable {X : Type*} [Lattice X] (V : Volume X)

variable (a b : X)

theorem slopeTail_continuous (n : ℕ) : Continuous (V.slopeTail a b n) :=
  ((V.F_continuous a b).sub ((V.F_continuous a b).comp (continuous_id.add continuous_const))).div_const _

theorem slopeTail_mul (n : ℕ) (x : ℝ) :
    V.slopeTail a b n x * step n = V.F a b x - V.F a b (x+step n) :=
  div_mul_cancel₀ _ (step_pos n).ne'

theorem slopeTail_average (n : ℕ) (s : ℝ) :
    2 * V.slopeTail a b n s = V.slopeTail a b (n+1) s + V.slopeTail a b (n+1) (s+step (n+1)) := by
  apply mul_right_cancel₀ (step_pos (n+1)).ne'
  rw [mul_right_comm,step_half,mul_comm (step n),V.slopeTail_mul,add_mul,
    V.slopeTail_mul,V.slopeTail_mul,add_assoc,← two_mul,step_half]
  ring

theorem slopeTail_forward (s : ℝ) : Monotone (fun n => V.slopeTail a b n s) := by
  apply monotone_nat_of_le_succ
  intro n
  have h := V.slopeTail_anti a b (n+1) (show s ≤ s+step (n+1) from le_add_of_nonneg_right (step_pos _).le)
  linarith only [h,V.slopeTail_average a b n s]

theorem slopeTail_backward (s : ℝ) : Antitone (fun n => V.slopeTail a b n (s-step n)) := by
  apply antitone_nat_of_succ_le
  intro n
  have h := V.slopeTail_average a b n (s-step n)
  rw [show s-step n+step (n+1) = s-step (n+1) by linarith only [step_half n]] at h
  have ht := V.slopeTail_anti a b (n+1)
    (show s-step n ≤ s-step (n+1) by linarith only [step_half n,step_pos (n+1)])
  linarith only [h,ht]

theorem slopeTail_before (s : ℝ) (n m : ℕ) : V.slopeTail a b n s ≤ V.slopeTail a b m (s-step m) :=
  ((V.slopeTail_forward a b s (le_max_left n m)).trans
    (V.slopeTail_anti a b _ (sub_le_self _ (step_pos _).le))).trans
    (V.slopeTail_backward a b s (le_max_right n m))

end Volume

end
end ZilberPink.Transport

/-! ## Monotonicity and right continuity -/

namespace ZilberPink.Transport

open Function Set Filter
open scoped Topology
noncomputable section

namespace Volume

variable {X : Type*} [Lattice X] (V : Volume X)

variable (a b : X)

def tail (s : ℝ) := ⨆ n : ℕ, V.slopeTail a b n s

theorem le_tail (s : ℝ) (n : ℕ) : V.slopeTail a b n s ≤ V.tail a b s := by
  apply le_ciSup (f := fun j => V.slopeTail a b j s) _ n
  exact ⟨1,by rintro _ ⟨j,rfl⟩; exact (V.slopeTail_range a b j s).2⟩

theorem tail_range (s : ℝ) : V.tail a b s ∈ Icc 0 1 :=
  ⟨(V.slopeTail_range a b 0 s).1.trans (V.le_tail a b s 0),ciSup_le fun n => (V.slopeTail_range a b n s).2⟩

theorem tail_next (s : ℝ) (n : ℕ) : V.tail a b (s+step n) ≤ V.slopeTail a b n s := by
  apply ciSup_le
  intro m
  simpa using V.slopeTail_before a b (s+step n) m n

theorem tail_anti : Antitone (V.tail a b) := fun _ _ h =>
  ciSup_le fun n => (V.slopeTail_anti a b n h).trans (V.le_tail a b _ n)

theorem tail_continuousRight (s : ℝ) : ContinuousWithinAt (V.tail a b) (Ici s) s := by
  apply tendsto_order.mpr
  constructor
  · intro r hr
    have he : ∃ n, r < V.slopeTail a b n s := by
      by_contra! hn
      exact (not_le_of_gt hr) (ciSup_le hn)
    obtain ⟨n,hn⟩ := he
    have hu := ((V.slopeTail_continuous a b n).tendsto s).eventually (lt_mem_nhds hn)
    exact (hu.filter_mono nhdsWithin_le_nhds).mono fun t ht => ht.trans_le (V.le_tail a b t n)
  intro r hr
  exact eventually_mem_nhdsWithin.mono fun t ht => (V.tail_anti a b ht).trans_lt hr

end Volume

end
end ZilberPink.Transport
