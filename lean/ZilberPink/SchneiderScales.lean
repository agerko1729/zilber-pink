import ZilberPink.RatioLogUniform

/-!
# Scales for propagation of elliptic Taylor zeros
-/

namespace ZilberPink.Schneider

open Filter Set RatioLog
open scoped Topology
noncomputable section

structure Scales (m k : ℕ) : Prop where
  large : 3000*(k+1)+4 ≤ m
  power : 16*m^66 ≤ 2^m

theorem eventually_scales (k : ℕ) : ∀ᶠ m : ℕ in atTop, Scales m k := by
  filter_upwards [eventually_ge_atTop (3000*(k+1)+4),power_large 16 66] with m hm hb
  unfold b at hb
  exact ⟨hm,by exact_mod_cast hb.le⟩

def budget (m k T : ℕ) := 1000*(k+1)*m*T

namespace Scales
variable {m k T : ℕ} (h : Scales m k)
include h

theorem four : 4 ≤ m := by have := h.large; omega
theorem inc {i j : ℕ} (hh : i ≤ j) : m^i ≤ m^j := Nat.pow_le_pow_right (by have := h.four; omega) hh
theorem many {i : ℕ} (hi : i ≤ 66) : 16*m^i ≤ 2^m := (Nat.mul_le_mul_left _ (h.inc hi)).trans h.power

theorem card : m^10 * m^10 ≤ 2^m := by
  rw [← pow_add]
  have := h.many (by decide : 10+10 ≤ 66)
  omega

theorem small {r : ℕ} (hr : r ≤ 2*m^66+1) : 2*m^10+2*r+6 ≤ 2^m := by
  have := h.power
  have := h.inc (by decide : 10 ≤ 66)
  have hm : 0 < m^66 := pow_pos (by have := h.four; omega) _
  omega

theorem surplus : 6*k*(2*m^19) < m^10*m^10 := by
  have hm := h.large
  have he : 0 < m^19 := pow_pos (by omega) _
  calc
    _ = (12*k)*m^19 := by ring
    _ < m*m^19 := Nat.mul_lt_mul_of_pos_right (by omega) he
    _ = _ := by ring

theorem stopping : (m^10+2)^6 ≤ m^66 := by
  have hm := h.four
  have hn : 0 < m^10 := pow_pos (by omega) _
  have ht : m^10+2 ≤ m^11 := by
    rw [show m^11 = m*m^10 from pow_succ' _ _]
    nlinarith only [hm,hn]
  exact (Nat.pow_le_pow_left ht 6).trans_eq (pow_mul m 11 6).symm

theorem room (ht : 0 < T) (ht' : T ≤ m^66) :
    Room m (budget m k T) (m^4) (m^72) (m^2) T := by
  have hm := h.four
  have hp : 0 < m := by omega
  have hd : 0 < m^66 := pow_pos hp _
  have hh : 3*budget m k T + 2 ≤ m^2*T := by
    have hz := Nat.mul_le_mul_right (m*T) h.large
    have he := mul_pos hp ht
    unfold budget
    nlinarith only [hz,he]
  refine ⟨pow_pos hp _,ht,pow_pos hp _,h.many (by decide),by have := h.power; omega,?_,?_,by omega⟩
  · have he : m ≤ m*T := Nat.le_mul_of_pos_right _ ht
    have hs : m ≤ m^3 := by simpa only [pow_one] using h.inc (by decide : 1 ≤ 3)
    have hg := Nat.mul_le_mul_right (m^3) (show 2 ≤ m by omega)
    have hf : m + m*m^2 ≤ m^4 := by nlinarith only [hs,hg]
    nlinarith only [he,Nat.mul_le_mul_right T hf]
  have hs := Nat.mul_le_mul_right T (h.inc (by decide : 2 ≤ 4))
  calc
    _ ≤ 4*(m^4*T) := by rw [mul_left_comm (m^4) 2]; omega
    _ ≤ m^2*(m^4*m^66) := Nat.mul_le_mul (by nlinarith) (Nat.mul_le_mul_left _ ht')
    _ = _ := by rw [← pow_add,← pow_add]

end Scales
end
end ZilberPink.Schneider
