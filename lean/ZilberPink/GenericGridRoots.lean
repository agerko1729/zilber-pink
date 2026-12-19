import ZilberPink.GenericGridDisks
import ZilberPink.NearbyRoots

/-!
# Simultaneous polynomial bounds at all scales near any center
-/

namespace ZilberPink.Separation

open Filter

theorem avoid_polynomials_all {I : Type} (F : ℕ → Finset I) (p : I → Polynomial ℂ) (N : ℕ → ℕ)
    (hd : ∀ k, ∀ i ∈ F k, (p i).natDegree ≤ k) (hc : ∀ k, (F k).card * k ≤ 2 ^ N k)
    (x : ℂ) (m : ℕ) :
    ∃ z : ℂ, dist z x < 4 * (2:ℝ)⁻¹ ^ m ∧ ∀ k, ∀ i ∈ F k,
      ‖(p i).leadingCoeff‖ * (2 : ℝ)⁻¹ ^ ((N k + m + k) * k) ≤ ‖(p i).eval z‖ := by
  classical
  let Z := fun k => (F k).biUnion (fun i => (p i).roots.toFinset)
  have hb (k) : (Z k).card ≤ 2 ^ N k := calc
    _ ≤ ∑ i ∈ F k, (p i).roots.toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ F k, k := Finset.sum_le_sum fun i hi =>
      (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (hd k i hi))
    _ ≤ _ := by simpa using hc k
  let ρ := fun k => (2 : ℝ)⁻¹ ^ (N k + m + k)
  have hρ (k) : 0 ≤ ρ k := by unfold ρ; positivity
  have hm (k) : (Z k).card * ρ k ≤ (2 : ℝ)⁻¹ ^ m * (2 : ℝ)⁻¹ ^ k := calc
    _ ≤ (2 : ℝ)^N k * ρ k := mul_le_mul_of_nonneg_right (by exact_mod_cast hb k) (hρ k)
    _ = _ := by simp [ρ, pow_add, inv_pow, mul_assoc]
  obtain ⟨z,hz,he⟩ := exists_avoiding_disks_all Z ρ (by positivity) hm x
  refine ⟨z,hz,?_⟩
  intro k i hi
  have h := he k
  by_cases hn : p i = 0
  · simp [hn]
  have ht : ‖(p i).leadingCoeff‖ * ρ k ^ (p i).natDegree ≤ ‖(p i).eval z‖ := by
    by_contra! hv
    obtain ⟨w,hw,hp⟩ := Specialization.exists_root_of_small_value _ _ (hρ k) hv
    have he : w ∈ Z k := Finset.mem_biUnion.mpr ⟨i,hi,Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hn).mpr hp)⟩
    exact (h w he).not_gt (by simpa only [Metric.mem_ball, dist_comm] using hw)
  rw [pow_mul]
  have hr : ρ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (hρ k) hr (hd k i hi)) (norm_nonneg _)).trans ht

end ZilberPink.Separation
