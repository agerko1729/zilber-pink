import ZilberPink.RatioLogRoom
import ZilberPink.RatioLogArithmetic
import ZilberPink.RatioLogInversion

/-!
# Propagation of vanishing on the integer grid
-/

namespace ZilberPink.RatioLog

open Filter Set CauchyJet
open scoped Topology
noncomputable section

def expense (L k m H S T : ℕ) := 3*m+H+(2*m+2)*(2*T)+k*(S*L)

variable {K : Type} [Field K] [NumberField K] {α β : K} {k m L S T A J V H : ℕ}
variable (C : Costs α β k m) (σ : K →+* ℂ) {w γ : ℂ} {c : Grid L → ℤ}

omit [NumberField K] in
include C in
theorem cost_bounds : ‖σ α‖ ≤ b k ∧ ‖σ β‖ ≤ b m := by
  have hk {x : K} {a n : ℕ} (ha : 0 < a) (hh : Sized ((a:K)*x) n) : ‖σ x‖ ≤ b n := by
    have he := hh.bound σ
    rw [map_mul,map_natCast,norm_mul,Complex.norm_natCast] at he
    exact (le_mul_of_one_le_left (norm_nonneg _) (show (1:ℝ) ≤ a by exact_mod_cast ha)).trans he
  exact ⟨hk C.apos C.first,hk C.bpos C.second⟩

structure Frequencies (w γ α : ℂ) (k m : ℕ) : Prop where
  period : Complex.exp w = 1
  lower : 1 ≤ ‖w‖
  upper : ‖w‖ ≤ b m
  bound : ‖γ‖ ≤ b m
  geometric : Complex.exp (w*γ) = α
  growth : 16*‖w‖*(1+‖γ‖) ≤ k*Real.log 2

private theorem row_le {s r : ℕ} (hs : s ≤ S) (hr : r ≤ 2*T) :
    2*m+(H+RowCost L k m s r) ≤ expense L k m H S T := by
  have h₁ : (2*m+1)*r ≤ (2*m+2)*(2*T) := Nat.mul_le_mul (by omega) hr
  have h₂ : k*(s*L) ≤ k*(S*L) := by gcongr
  unfold RowCost expense
  omega

include C σ in
theorem step (R : Room m A J V S T) (hL : L ≤ 2^m) (hc : ∀ i, |c i| ≤ 2^H)
    (hA : expense L k m H S T * (Module.finrank ℚ K + 1) ≤ A)
    (h : Frequencies w γ (σ α) k m) (hβ : ‖σ β-γ‖ ≤ (b V)⁻¹)
    (hz : ∀ s < S, ∀ r < 2*T, table α β c s r = 0) : ∀ r < 2*T, table α β c S r = 0 := by
  let f := signal w γ c
  have hl : (L:ℝ) ≤ b m := by unfold b; exact_mod_cast hL
  have hd (i) : ‖(c i:ℂ)‖ ≤ b H := by rw [Complex.norm_intCast,b]; exact_mod_cast hc i
  have he : expense L k m H S T ≤ A := (Nat.le_mul_of_pos_right _ (by omega)).trans hA
  have hp := disk_signal S R.nodes hl hd h.growth
  have hf : DiskBound f (16*S) (b A) :=
    ⟨hp.pos,hp.analytic,fun z h => (hp.bound z h).trans (b_mono (by unfold expense at he; omega))⟩
  have hh (s r : ℕ) (hs : s ≤ S) (hr : r < 2*T) :
      ‖table (σ α) (σ β) c s r - table (σ α) γ c s r‖ ≤ b A*(b V)⁻¹ := by
    refine (table_gap hl hd (cost_bounds C σ).1 (cost_bounds C σ).2 h.bound s r).trans ?_
    refine mul_le_mul (b_mono (le_trans ?_ he)) hβ (norm_nonneg _) (b_pos _).le
    unfold expense
    gcongr
  have ht (s r : ℕ) (hr : r < 2*T) :
      ‖coefficient (shift f s) r‖ ≤ b A*‖table (σ α) γ c s r‖ ∧
      ‖table (σ α) γ c s r‖ ≤ b A*‖coefficient (shift f s) r‖ := by
    have hr' : (r:ℝ) ≤ b m := by unfold b; exact_mod_cast (show r ≤ 2^m by have := R.jets; omega)
    have hu := compare_coefficient (c:=c) h.period h.lower h.upper h.geometric s r hr'
    have hg : m*r ≤ (2*m+2)*(2*T) := Nat.mul_le_mul (by omega) hr.le
    have ha := b_mono (show m*r ≤ A by unfold expense at he; omega)
    exact ⟨hu.1.trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _)),
      hu.2.trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _))⟩
  have hv (s : ℕ) (hs : s < S) (r : ℕ) (hr : r < 2*T) : ‖coefficient (shift f s) r‖ ≤ b A*b A*(b V)⁻¹ := by
    have hg := hh s r hs.le hr
    rw [← map_table,hz s hs r hr,map_zero,zero_sub,norm_neg] at hg
    rw [mul_assoc]
    exact (ht s r hr).1.trans (mul_le_mul_of_nonneg_left hg (b_pos _).le)
  intro r hr
  have hj := (ht S r hr).2.trans (mul_le_mul_of_nonneg_left (R.next_coefficient hf hv r) (b_pos _).le)
  apply C.zero_test σ hL hc
  apply lt_of_le_of_lt _ R.zero_error
  have hk := (Nat.mul_le_mul_right (Module.finrank ℚ K+1) (row_le (s:=S) le_rfl hr.le)).trans hA
  refine mul_le_mul (b_mono hk) ?_ (norm_nonneg _) (b_pos _).le
  linarith only [hj,hh S r le_rfl hr,norm_sub_norm_le (table (σ α) (σ β) c S r) (table (σ α) γ c S r)]

end
end ZilberPink.RatioLog
