import ZilberPink.ClusterMahler

/-!
# Counting a cluster by growth of Mahler measure

A factor outside the larger disk contributes
exactly the same to both products. Each factor
inside contributes at most the ratio of radii.
-/

namespace ZilberPink.Precision.LineApprox.LocalPacket.Cluster

open Polynomial
noncomputable section
open scoped NumberField

variable {t : ℂ} {r : ℝ} (hr : 0 < r)
include hr

private theorem ratio (s : Finset ℂ) :
    ∏ y ∈ s, max r ‖y-t‖ ≤
      (8:ℝ)^(s.filter (fun y => ‖y-t‖ < r)).card * ∏ y ∈ s, max (r/8) ‖y-t‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert y s hy ih =>
    rw [Finset.prod_insert hy,Finset.prod_insert hy,Finset.filter_insert]
    by_cases h : ‖y-t‖ < r
    · rw [if_pos h,Finset.card_insert_of_notMem (by simp [hy]),pow_succ, max_eq_left h.le]
      have he : r ≤ 8*max (r/8) ‖y-t‖ := by linarith [le_max_left (r/8) ‖y-t‖]
      convert mul_le_mul he ih (by positivity) (by positivity) using 1
      ring
    · rw [if_neg h,max_eq_right (le_of_not_gt h),max_eq_right (by linarith : r/8 ≤ ‖y-t‖),
        mul_left_comm]
      exact mul_le_mul_of_nonneg_left ih (norm_nonneg _)

def Band (p : Polynomial ℂ) (t : ℂ) (r A : ℝ) (N : ℕ) : Prop :=
  ∀ s : ℝ, r/8 ≤ s → s ≤ r → ∀ z : ℂ, ‖z-t‖ = s →
    (A*s)^N/2 ≤ ‖p.eval z‖ ∧ ‖p.eval z‖ ≤ 2*(A*s)^N

theorem count {p : Polynomial ℂ} (hm : p.Monic) (hs : p.Separable)
    {A : ℝ} (ha : 0 < A) {N : ℕ} (h : Band p t r A N) :
    ∃ S : Finset ℂ, N ≤ S.card ∧ ∀ y ∈ S, p.eval y = 0 ∧ ‖y-t‖ < r := by
  classical
  let s : Finset ℂ := ⟨p.roots,nodup_roots hs⟩
  let S := s.filter fun y => ‖y-t‖ < r
  refine ⟨S,?_,fun y hy => ⟨(mem_roots hm.ne_zero).mp (Finset.mem_filter.mp hy).1,(Finset.mem_filter.mp hy).2⟩⟩
  have he : p = ∏ y ∈ s, (X-C y) := (IsAlgClosed.splits p).eq_prod_roots_of_monic hm
  have h₁ := (scale_bound hr (by positivity) (h r (by linarith) le_rfl)).1
  have h₂ := (scale_bound (show 0 < r/8 by positivity) (by positivity) (h (r/8) le_rfl (by linarith))).2
  rw [he,scale_product t s hr] at h₁
  rw [he,scale_product t s (by positivity)] at h₂
  have hb : (A*r)^N/2 ≤ (8:ℝ)^S.card * (2*(A*(r/8))^N) :=
    (h₁.trans (ratio hr s)).trans (mul_le_mul_of_nonneg_left h₂ (by positivity))
  rw [show A*r=8*(A*(r/8)) by ring,mul_pow] at hb
  have hd : (8:ℝ)^N ≤ 4*8^S.card := (mul_le_mul_iff_left₀ (by positivity : 0 < (A*(r/8))^N)).mp
    (by linarith only [hb])
  by_contra! hn
  have he := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 8) (Nat.succ_le_of_lt hn)
  rw [pow_succ] at he
  linarith [show (0:ℝ) < 8^S.card by positivity]

end
end ZilberPink.Precision.LineApprox.LocalPacket.Cluster
