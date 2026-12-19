import ZilberPink.RectangleTailDilation

/-!
# Transferring quadratic tails through a triangle of relative laws
-/

namespace ZilberPink.Transport.Law

open Function Set Filter
open scoped Topology
noncomputable section

open MeasureTheory

variable (P Q R : Law) {s : ℝ}

theorem quadraticTail_le_above (hs : 0 ≤ s) : P.quadraticTail (2*s) ≤ 4*P.secondAbove s := by
  unfold secondAbove
  rw [← integral_const_mul]
  apply integral_mono (P.tail_integrable _) ((P.residual_sq_integrable hs).const_mul 4)
  intro x
  change (if 2*s < |x| then x^2 else 0) ≤ 4 * residual s x ^ 2
  split_ifs with h
  · have h' : |x| ≤ 2 * residual s x := by unfold residual; linarith only [h,le_max_left (|x|-s) 0]
    nlinarith only [pow_le_pow_left₀ (abs_nonneg x) h' 2,sq_abs x]
  exact mul_nonneg (by norm_num) (sq_nonneg _)

theorem SplitTest.tail (h : SplitTest P Q R) (hs : 0 ≤ s) :
    P.quadraticTail (4*s) ≤ 8*(Q.quadraticTail s + R.quadraticTail s) := by
  have hh := h.secondAbove P Q R (a := 1/2) (b := 1/2) (s := 2*s) (by norm_num) (by norm_num)
    (by positivity) (by norm_num)
  rw [show (1/2:ℝ)*(2*s) = s by ring] at hh
  have hv := P.quadraticTail_le_above (s := 2*s) (by positivity)
  rw [show 2*(2*s) = 4*s by ring] at hv
  linarith only [hv,hh,Q.secondAbove_le_tail hs,R.secondAbove_le_tail hs]

variable {I : Type*} {l : Filter I} {A B C : I → Law}

theorem smallTails_of_split (h : ∀ᶠ i in l, SplitTest (A i) (B i) (C i))
    (hb : SmallTails l B) (hc : SmallTails l C) : SmallTails l A := by
  intro ε hε
  obtain ⟨u,hu⟩ := hb (ε/16) (by positivity)
  obtain ⟨v,hv⟩ := hc (ε/16) (by positivity)
  let n := max u v
  refine ⟨4*n,?_⟩
  filter_upwards [h,hu,hv] with i hi hiu hiv
  have h₁ := (B i).quadraticTail_anti (show (u:ℝ) ≤ n from Nat.cast_le.mpr (le_max_left u v))
  have h₂ := (C i).quadraticTail_anti (show (v:ℝ) ≤ n from Nat.cast_le.mpr (le_max_right u v))
  rw [Nat.cast_mul,Nat.cast_ofNat]
  linarith only [hiu,hiv,h₁,h₂,hi.tail _ _ _ (s := n) (by positivity)]

end
end ZilberPink.Transport.Law
