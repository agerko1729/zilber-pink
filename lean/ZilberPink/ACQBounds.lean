import ZilberPink.ACQChains
import ZilberPink.ACQDual

/-!
# Two-sided bounds in graded coordinates
-/

namespace ZilberPink.Coordinates.WeightEstimate

open Matrix NormedSpace DiskMetric Module

variable {r : ℕ} {a : Fin r → ℤ} {w : ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
  {H : ℂ → Mat r} {B N : Mat r}

theorem sq_finite_sum {I : Type*} (hB : Polarized w a Q B) (f : I → Vec r) (s : Finset I) :
    sq w a Q B (∑ i ∈ s, f i) ≤ 2^s.card * ∑ i ∈ s, sq w a Q B (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [DiskMetric.sq,MetricCompact.quadratic]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,Finset.card_insert_of_notMem hi,pow_succ']
    refine (sq_sum hB _ _).trans ?_
    rw [mul_assoc,mul_add (2^s.card:ℝ)]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ih) (by norm_num)
    exact le_mul_of_one_le_left (DiskMetric.sq_nonneg hB _) (one_le_pow₀ (by norm_num))

theorem Shift.graded_bounds (h : Shift w a Q H (exp N)) (hn : IsNilpotent N)
    (hr : N.map (starRingEnd ℂ) = N) (D : Chains N) (s : D.Index) (K : ℝ) :
    ∃ b C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, b < z.im → |z.re| ≤ K →
      sq w a Q (H z) (D.B s) ≤ C * z.im ^ D.grade s ∧
      ∀ u, z.im ^ D.grade s * ‖D.B.coord s u‖^2 ≤ C * sq w a Q (H z) u := by
  rcases s with ⟨i,j⟩
  obtain ⟨b,C,hC,hb⟩ := h.log_bound hn hr (D.real_v i) (D.nil i) (Nat.le_of_lt_succ j.isLt) K
  let t : D.Index := ⟨i,Fin.last (D.l i)⟩
  obtain ⟨b',C',hC',hb'⟩ := h.dual_log_bound hn hr (D.B.coord t)
    (fun m => by rw [D.real_coord hr,Pi.star_single,star_one]) (D.dual_nil i) (Nat.sub_le (D.l i) j.val) K
  refine ⟨max 0 (max b b'),max C C',hC.trans (le_max_left ..),fun z hz hk => ?_⟩
  obtain ⟨hp,hz⟩ := max_lt_iff.mp hz
  obtain ⟨hz,hz'⟩ := max_lt_iff.mp hz
  constructor
  · rw [D.basis_eq]
    exact (hb z hz hk).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (zpow_nonneg hp.le _))
  intro u
  have hh := hb' z hz' hk u
  have he : (D.l i:ℤ) - 2 * (D.l i - j.val:ℕ) = -D.grade ⟨i,j⟩ := by
    unfold Chains.grade
    dsimp
    omega
  rw [show t = _ from rfl,D.dual_coord,he,_root_.zpow_neg,← mul_assoc,← div_eq_mul_inv] at hh
  rw [mul_comm]
  exact ((le_div_iff₀ (zpow_pos hp _)).mp hh).trans ((mul_le_mul_of_nonneg_left
    (le_max_right C C') (DiskMetric.sq_nonneg (h.horizontal _ hp).1 u)).trans_eq (mul_comm ..))

theorem Shift.norm_comparison (h : Shift w a Q H (exp N)) (hn : IsNilpotent N)
    (hr : N.map (starRingEnd ℂ) = N) (D : Chains N) (K : ℝ) :
    ∃ b C : ℝ, 0 < C ∧ ∀ z : ℂ, b < z.im → |z.re| ≤ K → ∀ u,
      D.normSq z.im u ≤ C * sq w a Q (H z) u ∧ sq w a Q (H z) u ≤ C * D.normSq z.im u := by
  classical
  choose b C hc hb using fun s => h.graded_bounds hn hr D s K
  obtain ⟨T,hT⟩ := (Set.finite_range b).bddAbove
  let c := 1 + ∑ s, C s
  have hc' : 0 < c := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun s _ => hc s)
  have hC (s) : C s ≤ c := (Finset.single_le_sum (fun t _ => hc t) (Finset.mem_univ s)).trans
    (le_add_of_nonneg_left zero_le_one)
  let t := (2:ℝ) ^ Fintype.card D.Index
  have ht : 1 ≤ t := one_le_pow₀ (by norm_num)
  refine ⟨max 0 T,t*c,by positivity,fun z hz hk u => ?_⟩
  obtain ⟨hz,hz'⟩ := max_lt_iff.mp hz
  have hB := (h.horizontal _ hz).1
  have hs (s) := hb s z ((hT (Set.mem_range_self s)).trans_lt hz') hk
  constructor
  · calc
      D.normSq z.im u ≤ ∑ s, C s * sq w a Q (H z) u := Finset.sum_le_sum fun s _ => (hs s).2 u
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left zero_le_one).trans
          (le_mul_of_one_le_left hc'.le ht)) (DiskMetric.sq_nonneg hB _)
  have hu := sq_finite_sum hB (fun s => D.B.repr u s • D.B s) Finset.univ
  rw [D.B.sum_repr] at hu
  refine hu.trans ?_
  rw [mul_assoc,Chains.normSq,Finset.mul_sum _ _ c]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => ?_) (zero_le_one.trans ht)
  rw [sq_smul,Basis.coord_apply]
  refine (mul_le_mul_of_nonneg_left ((hs s).1.trans (mul_le_mul_of_nonneg_right
    (hC s) (zpow_nonneg hz.le _))) (by positivity)).trans_eq ?_
  ring

end ZilberPink.Coordinates.WeightEstimate
