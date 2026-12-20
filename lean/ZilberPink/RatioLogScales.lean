import ZilberPink.RatioLogStep

/-!
# Polynomial interpolation parameters
-/

namespace ZilberPink.RatioLog

open Filter Set CauchyJet
open scoped Topology
noncomputable section

def initial (k m : ℕ) := 2*m+RowCost (m^4) k m (m^2) (2*m^5)+3

def cost (k : ℕ) := (24+2*k)*(k+1)

variable {s k m : ℕ}

theorem expense_le (hm : 4 ≤ m) (hs : m^2 ≤ s) :
    expense (m^4) k m (initial k m) s (m^5) ≤ (24+2*k)*(s*m^4) := by
  have hu : m*m^5 ≤ s*m^4 := by
    rw [show m*m^5 = m^2*m^4 by ring]
    exact Nat.mul_le_mul_right _ hs
  have hv : m ≤ s*m^4 := (Nat.le_mul_of_pos_right m (show 0 < m^5 by positivity)).trans hu
  have h₁ : (2*m+1)*(2*m^5) ≤ 6*(s*m^4) := calc
    _ ≤ (3*m)*(2*m^5) := Nat.mul_le_mul_right _ (by omega)
    _ = 6*(m*m^5) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hu
  have h₂ : (2*m+2)*(2*m^5) ≤ 6*(s*m^4) := calc
    _ ≤ (3*m)*(2*m^5) := Nat.mul_le_mul_right _ (by omega)
    _ = 6*(m*m^5) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hu
  have h₃ : k*(m^2*m^4) ≤ k*(s*m^4) := by gcongr
  unfold expense initial RowCost
  rw [show (24+2*k)*(s*m^4) = 24*(s*m^4) + 2*(k*(s*m^4)) by ring]
  omega

theorem room_of_scales (hm : 3*cost k+4 ≤ m) (hh : 16*m^5 ≤ 2^m) (hs : m^2 ≤ s) (hs' : s ≤ m^4) :
    Room m (cost k*(s*m^4)) (m^6) (m^12) s (m^5) := by
  have hm' : 4 ≤ m := by omega
  have hp (u v : ℕ) (h : u ≤ v) : m^u ≤ m^v := Nat.pow_le_pow_right (by omega) h
  have hS : 0 < s := lt_of_lt_of_le (by positivity) hs
  have hT : 0 < m^5 := by positivity
  have hU : 0 < s*m^4 := by positivity
  have hsave : cost k*(s*m^4) + cost k*(s*m^4) + cost k*(s*m^4) + 2 ≤ s*m^5 := by
    have h := Nat.mul_le_mul_right (s*m^4) hm
    rw [show m*(s*m^4) = s*m^5 by ring,
      show (3*cost k+4)*(s*m^4) = 3*(cost k*(s*m^4)) + 4*(s*m^4) by ring] at h
    omega
  refine ⟨hS,hT,by positivity,(Nat.mul_le_mul_left 16 (hs'.trans (hp _ _ (by decide)))).trans hh,
    by omega,?_,?_,hsave⟩
  · have hz : m ≤ m*(s*m^5) := Nat.le_mul_of_pos_right _ (by positivity)
    calc
      _ ≤ 2*m*(s*m^5) := by rw [mul_assoc]; omega
      _ ≤ m*m*(m^4*m^5) := by gcongr; omega
      _ = _ := by ring
  calc
    _ ≤ s*m^5 + m^6*(2*m^5) := by omega
    _ ≤ m^6*m^5 + m^6*(2*m^5) := Nat.add_le_add_right (Nat.mul_le_mul_right _ (hs'.trans (hp _ _ (by decide)))) _
    _ = 3*m^11 := by ring
    _ ≤ m*m^11 := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

theorem surplus (hm : 3*cost k+4 ≤ m) : 6*k*(m^2*(2*m^5)) < m^4*m^4 := by
  have hu : 12*k < m := by unfold cost at hm; nlinarith
  rw [show 6*k*(m^2*(2*m^5)) = (12*k)*m^7 by ring,show m^4*m^4=m*m^7 by ring]
  exact Nat.mul_lt_mul_of_pos_right hu (pow_pos (show 0 < m by omega) 7)

end
end ZilberPink.RatioLog
