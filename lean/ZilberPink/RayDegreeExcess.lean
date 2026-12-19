import ZilberPink.RayDegreeLeading

/-!
# Terms of excessive degree vanish after grouping by the exponent
-/

namespace ZilberPink.Coordinates.JointCusp.RayDegree

open Function Set Filter
open scoped Topology
noncomputable section

variable {v : ℕ → ℝ} (hv : Tendsto v atTop atTop) {w : ℤ} {C : ℝ}
include hv

theorem excess (E : Finset ℕ) (a : ℕ → ℂ)
    (h : ∀ᶠ n in atTop, ‖series E a (v n)‖ ≤ C * v n ^ w) :
    ∀ j ∈ E, w < (j:ℤ) → a j = 0 := by
  induction E using Finset.induction_on_max with
  | empty => simp
  | insert m E hm ih =>
    intro j hj hw
    have he : m ∉ E := fun h => (lt_irrefl _) (hm m h)
    have hj' := Finset.mem_insert.mp hj
    have hwm : w < (m:ℤ) := by
      rcases hj' with rfl | hh
      · exact hw
      exact hw.trans (Int.ofNat_lt.mpr (hm _ hh))
    have hl : Tendsto (fun n => C * (v n ^ w / v n ^ (m:ℤ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using (vanishes hv hwm).const_mul C
    have hz : a m = 0 := by
      refine tendsto_nhds_unique (leading hv E a m hm) (squeeze_zero_norm' ?_ hl)
      filter_upwards [hv.eventually (eventually_gt_atTop 0),h] with n hn h'
      rw [norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hn,zpow_natCast,← mul_div_assoc]
      exact div_le_div_of_nonneg_right h' (pow_nonneg hn.le _)
    rcases hj' with rfl | hh
    · exact hz
    apply ih _ j hh hw
    simpa only [series,Finset.sum_insert he,hz,zero_mul,zero_add] using h

theorem homogeneous {A : Type*} (S : Finset A) (b : A → ℂ) (d : A → ℕ)
    (h : ∀ᶠ n in atTop, ‖∑ i ∈ S, b i * (v n:ℂ)^(d i)‖ ≤ C * v n ^ w)
    {j : ℕ} (hj : w < j) : ∑ i ∈ S with d i = j, b i = 0 := by
  let E := insert j (S.image d)
  let a := fun m => ∑ i ∈ S with d i = m, b i
  apply excess hv (C := C) E a _ j (Finset.mem_insert_self _ _) hj
  refine h.mono fun n hn => ?_
  have he : series E a (v n) = ∑ i ∈ S, b i * (v n:ℂ)^(d i) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := d) (t := E)
      (fun i hi => Finset.mem_insert_of_mem (Finset.mem_image_of_mem d hi))]
    apply Finset.sum_congr rfl
    intro m _
    simp only [a,Finset.sum_mul]
    exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
  rwa [he]
end
end ZilberPink.Coordinates.JointCusp.RayDegree
