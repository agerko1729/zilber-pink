import ZilberPink.ADACutoff

/-! # Recovering a weight filtration from norm growth on real vectors -/

namespace ZilberPink.Coordinates.WeightEstimate.Chains

open Module Matrix Filter
open scoped Topology

variable {r : ℕ} {N M : Mat r} (D : Chains N) {j : ℤ} {v : Vec r}

private theorem normSq_le {t : ℝ} (ht : 1 ≤ t) (hv : v ∈ D.level j) :
    D.normSq t v ≤ t^j * D.normSq 1 v := by
  simp only [normSq,_root_.one_zpow,one_mul,Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  by_cases h : D.grade s ≤ j
  · exact mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ ht h) (by positivity)
  simp [(D.mem_level _ _).mp hv s (lt_of_not_ge h)]

theorem mem_level_iff_normSq : v ∈ D.level j ↔ ∃ C : ℝ, ∀ᶠ t : ℝ in atTop, D.normSq t v ≤ t^j * C := by
  constructor
  · exact fun hv => ⟨_,(eventually_ge_atTop 1).mono fun _ ht => D.normSq_le ht hv⟩
  rintro ⟨C,hC⟩
  refine (D.mem_level _ _).mpr fun s hs => ?_
  by_contra hn
  have hp := pow_pos (norm_pos_iff.mpr hn) 2
  obtain ⟨t,ht,hb⟩ := ((eventually_gt_atTop (max 1 (C / ‖D.B.coord s v‖^2))).and hC).exists
  obtain ⟨ht,hh⟩ := max_lt_iff.mp ht
  have ht' : 0 < t := zero_lt_one.trans ht
  have hu : t^(j+1) * ‖D.B.coord s v‖^2 ≤ t^j * C := calc
    _ ≤ t^(D.grade s) * ‖D.B.coord s v‖^2 :=
      mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ ht.le (by omega)) hp.le
    _ ≤ D.normSq t v := Finset.single_le_sum (f := fun a => t^D.grade a * ‖D.B.coord a v‖^2)
      (fun s _ => by positivity) (Finset.mem_univ s)
    _ ≤ _ := hb
  rw [zpow_add₀ ht'.ne',zpow_one,mul_assoc] at hu
  exact ((div_lt_iff₀ hp).mp hh).not_ge (le_of_mul_le_mul_left hu (zpow_pos ht' j))

theorem level_le_of_comparison (E : Chains M) (hr : N.map (starRingEnd ℂ) = N)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ᶠ t : ℝ in atTop, ∀ v, star v = v → E.normSq t v ≤ C * D.normSq t v) (j : ℤ) :
    D.level j ≤ E.level j := by
  have he (v : Vec r) (hv : star v = v) (hj : v ∈ D.level j) : v ∈ E.level j := by
    obtain ⟨b,hb⟩ := D.mem_level_iff_normSq.mp hj
    refine E.mem_level_iff_normSq.mpr ⟨C*b,?_⟩
    filter_upwards [h,hb] with t ht hb
    exact ((ht _ hv).trans (mul_le_mul_of_nonneg_left hb hC)).trans_eq (mul_left_comm ..)
  intro v hv
  rw [← D.B.sum_repr v]
  refine (E.level j).sum_mem fun s _ => ?_
  by_cases hs : j < D.grade s
  · rw [← Basis.coord_apply,(D.mem_level _ _).mp hv s hs,zero_smul]
    exact (E.level j).zero_mem
  refine (E.level j).smul_mem _ (he _ (D.real_basis hr s) ((D.mem_level _ _).mpr fun t ht => ?_))
  have hne : s ≠ t := by rintro rfl; exact hs ht
  simp [Basis.coord_apply,hne]

end ZilberPink.Coordinates.WeightEstimate.Chains
