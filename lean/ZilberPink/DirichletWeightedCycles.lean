import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# An averaged deficit cannot decrease at a uniform rate
-/

namespace ZilberPink.Energy.Dirichlet.Weighted

theorem no_deficit {g : ℕ → ℝ} {δ b M : ℝ} (hδ : 0 < δ) (hb : 0 < b) (hM : 0 ≤ M)
    (h0 : g 0 < b) (h1 : M*g 0 ≤ b)
    (hn : ∀ j : ℕ, (j:ℝ)*δ ≤ 1 → 0 ≤ g (j+1))
    (hd : ∀ j : ℕ, (j:ℝ)*δ ≤ 1 → g (j+1) ≤ g j + δ*(M*g j - 2*b)) : False := by
  have he (n : ℕ) : (∀ j < n, (j:ℝ)*δ ≤ 1) → g n ≤ g 0 - (n:ℝ)*δ*b := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro ha
      have hh := ih fun j hj => ha j (Nat.lt_succ_of_lt hj)
      have hi : g n ≤ g 0 := hh.trans (sub_le_self _ (by positivity))
      have ht := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hi hM).trans h1) hδ.le
      have hv := hd n (ha n (Nat.lt_succ_self n))
      rw [Nat.cast_add,Nat.cast_one]
      linarith only [ht,hh,hv]
  obtain ⟨N,hN⟩ := exists_nat_gt (1/δ)
  have hpos : ∃ n : ℕ, 1 < (n:ℝ)*δ := ⟨N,(div_lt_iff₀ hδ).mp hN⟩
  classical
  have hlt := Nat.find_spec hpos
  have hle (j : ℕ) (hj : j < Nat.find hpos) := le_of_not_gt (Nat.find_min hpos hj)
  have hh := he (Nat.find hpos) hle
  have hn0 : Nat.find hpos ≠ 0 := by intro hz; simp [hz] at hlt; linarith only [hlt]
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  have hf := hn m (hle m (hm.symm ▸ Nat.lt_succ_self m))
  have ht := mul_lt_mul_of_pos_right hlt hb
  rw [hm] at ht hh
  linarith only [hf,ht,hh,h0]

end ZilberPink.Energy.Dirichlet.Weighted
