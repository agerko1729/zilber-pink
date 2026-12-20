import ZilberPink.SchneiderSignalGap
import ZilberPink.SchneiderClearance

/-! Clearing a bivariate grid with the same denominator for every term. -/

namespace ZilberPink.Schneider

open Filter CauchyJet RatioLog
open scoped Topology
noncomputable section

variable {m L S H : ℕ} {c : Grid L → ℤ} {f g h k : ℂ → ℂ}

def gridFactor (f g : ℂ → ℂ) (i : Fin L) (z : ℂ) := f z^i.val * g z^(L-i.val)

theorem gridFactor_eq {z x : ℂ} (he : f z = x*g z) (i : Fin L) :
    gridFactor f g i z = x^i.val * g z^L := by
  rw [gridFactor,he,mul_pow,mul_assoc,← pow_add,Nat.add_sub_of_le i.isLt.le]

theorem gridFactor_le (hf : DiskBound f (16*S) (b (S^4))) (hg : DiskBound g (16*S) (b (S^4))) (i : Fin L) :
    DiskBound (gridFactor f g i) (16*S) (b (S^4*L)) := by
  refine ⟨hf.pos,fun z hz => ((hf.analytic z hz).pow _).mul ((hg.analytic z hz).pow _),fun z hz => ?_⟩
  rw [gridFactor,norm_mul,norm_pow,norm_pow,b_mul]
  calc
    _ ≤ b (S^4)^i.val * b (S^4)^(L-i.val) := mul_le_mul
      (pow_le_pow_left₀ (norm_nonneg _) (hf.bound z hz) _) (pow_le_pow_left₀ (norm_nonneg _) (hg.bound z hz) _)
      (by positivity) (pow_nonneg (b_pos _).le _)
    _ = _ := by rw [← pow_add,Nat.add_sub_of_le i.isLt.le]

def gridProduct (f g h k : ℂ → ℂ) (c : Grid L → ℤ) (z : ℂ) :=
  ∑ i, (c i:ℂ) * (gridFactor f g i.1 z * gridFactor h k i.2 z)

theorem gridProduct_eq {z x y : ℂ} (he : f z = x*g z) (hh : h z = y*k z) :
    gridProduct f g h k c z = (g z*k z)^L * (∑ i, (c i:ℂ) * (x^i.1.val * y^i.2.val)) := by
  rw [gridProduct,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [gridFactor_eq he,gridFactor_eq hh,mul_pow]
  ring

theorem gridProduct_le (hL : L*L ≤ 2^m) (hc : ∀ i, ‖(c i:ℂ)‖ ≤ b H)
    (hf : DiskBound f (16*S) (b (S^4))) (hg : DiskBound g (16*S) (b (S^4)))
    (hh : DiskBound h (16*S) (b (S^4))) (hk : DiskBound k (16*S) (b (S^4))) :
    DiskBound (gridProduct f g h k c) (16*S) (b (H+m+2*L*S^4)) := by
  let a := gridFactor_le (L:=L) hf hg
  let d := gridFactor_le (L:=L) hh hk
  refine ⟨hf.pos,fun z hz => Finset.analyticAt_fun_sum _ fun i _ =>
    analyticAt_const.mul (((a i.1).analytic z hz).mul ((d i.2).analytic z hz)),fun z hz => ?_⟩
  rw [gridProduct,show H+m+2*L*S^4 = m+(H+(S^4*L+S^4*L)) by ring,b_add,b_add,b_add]
  have h₁ := b_pos H
  have h₂ := b_pos (S^4*L)
  apply grid_sum hL (by positivity)
  intro i
  rw [norm_mul,norm_mul]
  exact mul_le_mul (hc i) (mul_le_mul ((a i.1).bound z hz) ((d i.2).bound z hz)
    (norm_nonneg _) h₂.le) (by positivity) h₁.le

theorem gridDenominator (L : ℕ) {ρ : ℝ}
    (hg : DiskBound g (16*S) (b (S^4))) (hk : DiskBound k (16*S) (b (S^4)))
    (h₁ : ∀ z : ℂ, ‖z‖ ≤ ρ → 1 ≤ b (S^4)*‖g z‖)
    (h₂ : ∀ z : ℂ, ‖z‖ ≤ ρ → 1 ≤ b (S^4)*‖k z‖) :
    DiskBound (fun z => (g z*k z)^L) (16*S) (b (2*L*S^4)) ∧
      ∀ z : ℂ, ‖z‖ ≤ ρ → 1 ≤ b (2*L*S^4)*‖(g z*k z)^L‖ := by
  rw [show 2*L*S^4 = (S^4+S^4)*L by ring,b_mul,b_add]
  refine ⟨⟨hg.pos,fun z hz => ((hg.analytic z hz).mul (hk.analytic z hz)).pow L,fun z hz => ?_⟩,fun z hz => ?_⟩
  · rw [norm_pow,norm_mul]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul (hg.bound z hz) (hk.bound z hz) (norm_nonneg _) (b_pos _).le) _
  rw [norm_pow,norm_mul,← mul_pow,mul_mul_mul_comm]
  exact one_le_pow₀ (one_le_mul_of_one_le_of_one_le (h₁ z hz) (h₂ z hz))

end
end ZilberPink.Schneider
