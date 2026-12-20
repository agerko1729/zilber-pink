import ZilberPink.NeatTranslateInjective

/-!
# No finite modular value at a deleted level-four parameter
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

namespace NeatMarker

def top (x : ℂ) := 256 * (den x ^ 2 - den x * num x + num x ^ 2)^3
def bot (x : ℂ) := num x ^ 2 * den x ^ 2 * (den x - num x)^2

theorem valid_iff (x : ℂ) : x ∈ valid ↔ num x ≠ 0 ∧ den x ≠ 0 ∧ den x - num x ≠ 0 := by
  change num x / den x ≠ 0 ∧ num x / den x ≠ 1 ↔ _
  by_cases hd : den x = 0
  · simp [hd]
  rw [sub_ne_zero,ne_comm (a := den x) (b := num x)]
  simp [hd,div_eq_one_iff_eq hd]

theorem formula {x : ℂ} (hx : x ∈ valid) : J x = top x / bot x := by
  obtain ⟨hn,hd,hh⟩ := (valid_iff x).mp hx
  change jInvariant (num x / den x) = _
  unfold top bot jInvariant
  field_simp

theorem graph_iff (x t : ℂ) : t * bot x = top x ↔ x ∈ valid ∧ t = J x := by
  have hn (h : num x = 0) : x = 0 := by simpa [num] using h
  by_cases hv : x ∈ valid
  · obtain ⟨ha,hb,hc⟩ := (valid_iff x).mp hv
    have h : bot x ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hb)) (pow_ne_zero _ hc)
    simp only [hv,true_and,formula hv,eq_div_iff h]
  rw [iff_false_intro hv,false_and,iff_false]
  by_cases ha : num x = 0
  · simp [hn ha,bot,top,num,den]
  by_cases hb : den x = 0
  · rw [eq_comm]; simp [bot,top,hb,ha]
  have hc : den x = num x := sub_eq_zero.mp (not_ne_iff.mp (fun h => hv ((valid_iff x).mpr ⟨ha,hb,h⟩)))
  rw [eq_comm]; simp [bot,top,hc,ha,pow_two]

theorem closed_graph : IsClosed {p : ℂ × ℂ | p.2 * bot p.1 = top p.1} := by
  unfold bot top num den
  exact isClosed_eq (by fun_prop) (by fun_prop)

end NeatMarker
end
end ZilberPink.Legendre
