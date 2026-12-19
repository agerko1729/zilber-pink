import ZilberPink.RectangleTailDilation

/-!
# Optimizing a quadratic bound over positive splittings
-/

namespace ZilberPink.Transport

open Function Set Filter
open scoped Topology
noncomputable section

theorem optimize_split {p q r : ℝ} (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : ∀ a b : ℝ, 0 < a → 0 < b → a+b = 1 → p^2 ≤ q^2/a + r^2/b) : p ≤ q+r := by
  have hb (x y : ℝ) (hx : q < x) (hy : r < y) : p ≤ x+y := by
    have hx' := hq.trans_lt hx
    have hy' := hr.trans_lt hy
    have ht := add_pos hx' hy'
    have hi := h _ _ (div_pos hx' ht) (div_pos hy' ht)
      (by rw [← add_div,div_self ht.ne'])
    have hu : q^2 / (x/(x+y)) + r^2 / (y/(x+y)) ≤ (x+y)^2 := by
      calc
        _ ≤ x^2/(x/(x+y)) + y^2/(y/(x+y)) :=
          add_le_add (div_le_div_of_nonneg_right (pow_le_pow_left₀ hq hx.le 2) (by positivity))
            (div_le_div_of_nonneg_right (pow_le_pow_left₀ hr hy.le 2) (by positivity))
        _ = _ := by field_simp
    nlinarith only [hi.trans hu,ht]
  apply le_of_forall_pos_le_add
  intro ε hε
  have ht := hb (q+ε/2) (r+ε/2) (by linarith) (by linarith)
  linarith only [ht]

end
end ZilberPink.Transport
