import ZilberPink.SchneiderArithmetic
import ZilberPink.SchneiderScales

/-!
# Cost of one elliptic extrapolation and the following arithmetic test
-/

namespace ZilberPink.Schneider

open Filter Set RatioLog
open scoped Topology
noncomputable section

def seedCost (m : ℕ) := m + expense m (m^10) (2*m^19) + 3

namespace Scales

variable {m k T : ℕ} (h : Scales m k) (ht : m^19 ≤ T)
include h ht

theorem pos : 0 < T := lt_of_lt_of_le (pow_pos (by have := h.four; omega) 19) ht

theorem size_le : m^10 ≤ T := (h.inc (by decide : 10 ≤ 19)).trans ht

private theorem cost_le {r : ℕ} (hr : r ≤ 2*T+1) : expense m (m^10) r ≤ 22*m*T := by
  have h₁ : 5*m+3 ≤ 6*m := by have := h.four; omega
  have h₂ : r ≤ 3*T := by have := h.pos ht; omega
  unfold expense
  calc
    _ ≤ 4*m*T + (6*m)*(3*T) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (h.size_le ht)) (Nat.mul_le_mul h₁ h₂)
    _ = _ := by ring

theorem seed_le : seedCost m ≤ 30*m*T := by
  have h₁ := h.cost_le ht (show 2*m^19 ≤ 2*T+1 by omega)
  have h₂ := Nat.le_mul_of_pos_right m (h.pos ht)
  unfold seedCost
  nlinarith only [h.four,h₁,h₂]

theorem allowance : seedCost m + 100*m*(m^10+2*T+4) + 100*m^10*(m^2)^4 ≤ budget m k T := by
  have h₁ : m^10+2*T+4 ≤ 7*T := by have := h.pos ht; have := h.size_le ht; omega
  have h₂ : m^10*(m^2)^4 ≤ T := by
    rw [← pow_mul,← pow_add]
    exact (h.inc (by decide)).trans ht
  have h₃ := Nat.mul_le_mul_right T h.four
  have h₄ : 1000*m*T ≤ budget m k T := by unfold budget; gcongr; omega
  refine le_trans ?_ h₄
  rw [mul_assoc 100 (m^10)]
  nlinarith only [Nat.mul_le_mul_left (100*m) h₁,h₂,h₃,h.seed_le ht]

theorem test_le {r : ℕ} (hr : r ≤ 2*T+1) : testCost m (m^10) r (seedCost m) k ≤ budget m k T := by
  have h₁ := Nat.le_mul_of_pos_right m (h.pos ht)
  have h₂ : r ≤ 3*T := by have := h.pos ht; omega
  unfold testCost budget
  calc
    _ ≤ (m*T+(30*m*T+22*m*T))*k + (4*m*(3*T)+2*m*T) := by
      exact Nat.add_le_add (Nat.mul_le_mul_right k (Nat.add_le_add h₁
        (Nat.add_le_add (h.seed_le ht) (h.cost_le ht hr))))
        (Nat.add_le_add (Nat.mul_le_mul_left _ h₂) (Nat.mul_le_mul_left _ (h.size_le ht)))
    _ ≤ _ := by ring_nf; omega

end Scales
end
end ZilberPink.Schneider
