import ZilberPink.VolumeThreshold

/-!
# Decreasing increments from adjoining a shifted lattice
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
