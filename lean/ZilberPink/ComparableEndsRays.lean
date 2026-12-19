import ZilberPink.ComparableEndsCone
import ZilberPink.ComparableEndsLevel

/-! # A common weight filtration for all positive integral rays -/

namespace ZilberPink.Coordinates.JointCusp.Pencils

open NormedSpace DiskMetric WeightEstimate Matrix Set Filter
open scoped Topology

variable {k d r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {H : Vec k × Vec d → Mat r} {N : Fin k → Mat r}
    (h : JointCusp.Pencils w a Q H (fun i => exp (N i))) (hn : Logs N)
    {m n : Fin k → ℕ} (hm : ∀ i, 0 < m i) (hm' : ∀ i, 0 < n i)
    (D : Chains (generator N (index m))) (E : Chains (generator N (index n)))

include h hn hm

theorem sector_norm (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in atTop, ∀ x ∈ sector k d A t, ∀ v, star v = v →
      D.normSq t v ≤ C * sq w a Q (H x) v ∧ sq w a Q (H x) v ≤ C * D.normSq t v := by
  obtain ⟨R,hR⟩ := (finite_range (fun i => (m i:ℝ))).bddAbove
  let B := max (max A R) 1
  have hB : 0 < B := zero_lt_one.trans_le (le_max_right ..)
  obtain ⟨C,hC,hc⟩ := h.compare_sector hB
  obtain ⟨b,P,hP,hp⟩ := (h.ray hn hm (Metric.mem_ball_self zero_lt_one)).norm_comparison
    (nilpotent_generator hn.commute hn.nilp _) (hn.rational_ray m (starRingAut (R := ℂ))) D 1
  refine ⟨P*C,mul_pos hP hC,?_⟩
  filter_upwards [eventually_gt_atTop (max b 0)] with t ht x hx v hv
  obtain ⟨ht,ht'⟩ := max_lt_iff.mp ht
  let z := (t:ℂ)*Complex.I
  have hz : z.im = t := by simp [z]
  have hs := hp z (hz.symm ▸ ht) (by simp [z]) v
  rw [hz] at hs
  have hi : ∀ i, (m i:ℝ) ≤ B := fun i => (hR (mem_range_self i)).trans (le_max_of_le_left (le_max_right ..))
  have h₁ : (z • index m,(0:Vec d)) ∈ sector k d B t := ray_sector hm hi ht'.le
  have h₂ : x ∈ sector k d B t := ⟨hx.1,fun i => ⟨(hx.2 i).1,(hx.2 i).2.trans
    (mul_le_mul_of_nonneg_right (le_max_of_le_left (le_max_left ..)) ht'.le)⟩⟩
  constructor
  · rw [mul_assoc]
    exact hs.1.trans (mul_le_mul_of_nonneg_left (hc _ ht' _ h₂ _ h₁ _ hv) hP.le)
  rw [mul_comm P,mul_assoc]
  exact (hc _ ht' _ h₁ _ h₂ _ hv).trans (mul_le_mul_of_nonneg_left hs.2 hC.le)

include hm' in
private theorem level_le (j : ℤ) : D.level j ≤ E.level j := by
  obtain ⟨C,hC,hc⟩ := h.sector_norm hn hm D 1
  obtain ⟨P,hP,hp⟩ := h.sector_norm hn hm' E 1
  refine D.level_le_of_comparison E (hn.rational_ray m (starRingAut (R := ℂ))) (mul_nonneg hP.le hC.le) ?_ j
  filter_upwards [hc,hp,eventually_ge_atTop (0:ℝ)] with t hc hp ht v hv
  have hx : (((t:ℂ)*Complex.I) • index (1 : Fin k → ℕ),(0:Vec d)) ∈ sector k d 1 t :=
    ray_sector (fun _ => zero_lt_one) (fun _ => by simp) ht
  rw [mul_assoc]
  exact (hp _ hx v hv).1.trans (mul_le_mul_of_nonneg_left (hc _ hx v hv).2 hP.le)

include hm' in
theorem level_eq (j : ℤ) : D.level j = E.level j :=
  le_antisymm (level_le h hn hm hm' D E j) (level_le h hn hm' hm E D j)

theorem lowers_weight (i : Fin k) (j : ℤ) {v : Vec r} (hv : v ∈ D.level j) :
    (N i).mulVec v ∈ D.level (j-2) := by
  let n := m + Pi.single i 1
  have h₁ : ∀ l, 0 < n l := fun l => lt_of_lt_of_le (hm l) (Nat.le_add_right ..)
  have he : index n = index m + Pi.single i 1 := by
    funext l
    by_cases h : l = i <;> simp [index,n,h]
  have he' : N i = generator N (index n) - generator N (index m) := by
    rw [he]
    have hh (z t : Vec k) : generator N (z+t) = generator N z + generator N t := by
      simp only [generator,Pi.add_apply,add_smul,Finset.sum_add_distrib]
    rw [hh,generator_single,one_smul,add_sub_cancel_left]
  obtain ⟨E⟩ := exists_chains (hn.rational_ray n) (nilpotent_generator hn.commute hn.nilp _)
  have hj := h.level_eq hn hm h₁ D E
  rw [he',sub_mulVec]
  exact (D.level _).sub_mem ((hj _).symm ▸ E.lowers_level j (hj j ▸ hv)) (D.lowers_level j hv)

end ZilberPink.Coordinates.JointCusp.Pencils
