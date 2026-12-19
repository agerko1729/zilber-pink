import ZilberPink.YDDisk
import Mathlib.Topology.Order.IntermediateValue

/-!
# Subdividing a path by a monotone cost

Retain both endpoints. Subdivide each increase of one third
in cost, with a possible final interval of zero cost.
-/

namespace ZilberPink.Energy

open Set

noncomputable section

theorem mesh_of_cost {s t : ℝ} (hst : s ≤ t) {f : ℝ → ℝ}
    (hc : ContinuousOn f (Icc s t)) (hm : MonotoneOn f (Icc s t)) (h₀ : f s = 0) :
    ∃ (n : ℕ) (w : ℕ → ℝ), (n : ℝ) + 1 ≤ 3 * f t + 2 ∧
      w 0 = s ∧ w n = t ∧ (∀ i, w i ∈ Icc s t) ∧
      ∀ i < n, w i ≤ w (i+1) ∧ f (w (i+1)) - f (w i) ≤ 1/3 := by
  have hs := left_mem_Icc.mpr hst
  have ht := right_mem_Icc.mpr hst
  have hp : 0 ≤ f t := h₀ ▸ hm hs ht hst
  let k := ⌊3 * f t⌋₊
  have hk : (k : ℝ) ≤ 3 * f t := Nat.floor_le (by positivity)
  have hk' : 3 * f t < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hex (i : ℕ) : ∃ u ∈ Icc s t, (i = 0 → u = s) ∧
      (k < i → u = t) ∧ (i ≤ k → f u = (i : ℝ) / 3) := by
    by_cases hi : i = 0
    · subst i
      exact ⟨s,hs,fun _ => rfl,by omega,by simp [h₀]⟩
    by_cases hh : k < i
    · exact ⟨t,ht,by simp [hi],fun _ => rfl,by omega⟩
    have hi' : (i : ℝ) ≤ k := by exact_mod_cast le_of_not_gt hh
    have hu : (i : ℝ) / 3 ∈ Icc (f s) (f t) := ⟨by rw [h₀]; positivity, by linarith⟩
    obtain ⟨u,hu,he⟩ := intermediate_value_Icc hst hc hu
    exact ⟨u, hu, by simp [hi], by simp [hh], fun _ => he⟩
  choose w hw hws hwt hwf using hex
  refine ⟨k+1,w,by push_cast; linarith,hws 0 rfl,hwt _ (by omega),hw,fun i hi => ?_⟩
  have he := hwf i (by omega)
  by_cases hl : i = k
  · subst i
    rw [hwt (k+1) (by omega)]
    exact ⟨(hw k).2,by linarith⟩
  have he' := hwf (i+1) (by omega)
  push_cast at he'
  refine ⟨?_,by linarith⟩
  by_contra! h
  linarith [hm (hw (i+1)) (hw i) h.le]

end
end ZilberPink.Energy
