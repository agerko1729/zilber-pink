import ZilberPink.RayDegreeCost
import ZilberPink.RayDegreeFrozen

/-!
# Extrapolating ray bounds by subtracting groups of frozen terms
-/

namespace ZilberPink.Coordinates.JointCusp.RayDegree

open Function Set Filter
open scoped Topology
noncomputable section

open Tower
variable {k : ℕ} {A : Type*} (S : Finset A) (p : A → Ex k) (c : A → ℂ)
  (g : Index k → A → ℂ) {ν : Index k → ℤ} {T : List (Index k)} {y : Index k → ℝ}
  {v : ℕ → ℝ} {N : ℕ} {M : ℝ}

theorem estimate (ht : T.Pairwise (· ⊆ ·)) (hy : admissible y 1 T)
    (hv : Tendsto v atTop atTop)
    (hd : ∀ a ∈ S, ∀ I, (deg (p a) I : ℤ) ≤ ν I + N)
    (h : ∀ a ∈ S, ∀ I, crossing ν (p a) T = some I → rays S p (g I) (height y T) I (ν I) v)
    (hc : ∀ a ∈ S, ‖c a‖ ≤ M)
    (he : ∀ a ∈ S, ∀ I, crossing ν (p a) T = some I → ‖c a - g I a‖ * y I^N ≤ M) :
    ‖value S p c (height y T)‖ ≤ (S.card : ℝ) * M * factor y ν T := by
  let Y := height y T
  let r := fun a => crossing ν (p a) T
  let d := fun a => c a - frozen g a (r a)
  have hh : value S p d Y = value S p c Y := by
    simp only [value,d,sub_mul,Finset.sum_sub_distrib]
    rw [show (∑ a ∈ S, frozen g a (r a) * (mon Y (p a) : ℂ)) = 0 from frozen_sum S p g ht hv h,sub_zero]
  change ‖value S p c Y‖ ≤ _
  rw [← hh,value,mul_assoc,← nsmul_eq_mul,← Finset.sum_const]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha => ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mon_factor _ hy ht,abs_of_pos (factor_pos _ hy zero_lt_one)]
  have ha' : ‖d a‖ * cost y N (r a) ≤ M := by
    cases ht' : r a with
    | none => simpa only [d,ht',frozen,sub_zero,cost,mul_one] using hc a ha
    | some I => simpa only [d,ht',frozen,cost] using he a ha I ht'
  calc
    _ ≤ ‖d a‖ * (factor y ν T * cost y N (r a)) :=
      mul_le_mul_of_nonneg_left (cost_bound (hd a ha) hy) (norm_nonneg _)
    _ = (‖d a‖ * cost y N (r a)) * factor y ν T := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ha' (factor_pos _ hy zero_lt_one).le
end
end ZilberPink.Coordinates.JointCusp.RayDegree
