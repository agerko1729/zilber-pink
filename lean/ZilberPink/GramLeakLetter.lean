import ZilberPink.GramLeakUnits
import ZilberPink.GramLeakRegister

namespace ZilberPink.GramLeak

open Set Function Filter
open scoped Topology
noncomputable section

open RiemannCover FrameTaylor Matrix
variable {P : Finset ℂ} {n : ℕ} {M : Model P n}
    {G : Type} [Group G] {D : ArithmeticFrame.Deck M G} {h : M.IsArithmetic}
    (A : ArithmeticFrame.Frame D h) {I : Type} [Fintype I] [DecidableEq I] (ρ : G →* Equiv.Perm I)
    (x y : M.Ω) (d l : ℕ)

open CauchyGate
variable (m : ℕ) (a R J : ℝ)

/-- For a path the remaining datum is the leak of the meromorphic
operator on the circles. For a change of labels it is just the
ordinary register comparison. -/
def tested (X Y : Frame I) : Step M I → Prop
  | .perm e => a * leak (e⁻¹.permMatrix ℂ) X Y ≤ Fintype.card I * (J/(a*d))
  | .path p q _ =>
    (M.π q).val ≠ (M.π p).val ∧ ‖(M.π q).val-(M.π p).val‖ ≤ R ∧
      ∃ s t : ℂ, s ≠ 0 ∧ t ≠ 0 ∧ ‖s⁻¹‖ ≤ R ∧ ‖t⁻¹‖ ≤ R ∧
        a^2 * leak (circle A ρ p q d (m*d) s t) (copies d X) (copies (m*d) Y) ≤ Fintype.card I * J

def testedWord (X : ℕ → Frame I) : List (Step M I) → Prop
  | [] => True
  | i :: s => tested A ρ d m a R J (X s.length) (X (s.length+1)) i ∧ testedWord X s

def perMode (d m : ℕ) (a R J : ℝ) := J/(a*d) + (12*(m:ℝ)^2*Real.log (4*R))*(a*d)

theorem letter_bound [Nonempty I] (ha : 0 < a) (hR : 1 ≤ R) (hd : 0 < d) (hm : 0 < m)
    (X Y : Frame I) (i : Step M I) (hi : tested A ρ d m a R J X Y i) :
    a * leak (i.actual A ρ d (m*d)) (copies d X) (copies d Y) ≤
      (d:ℝ)*Fintype.card I*perMode d m a R J := by
  have hc : (0:ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos (α := I)
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have hl : 0 ≤ Real.log (4*R) := Real.log_nonneg (by linarith)
  cases i with
  | perm e =>
    rw [Step.actual,leak_register,mul_left_comm]
    have hi' : a * leak (e⁻¹.permMatrix ℂ) X Y ≤ Fintype.card I * perMode d m a R J :=
      hi.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hc.le)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hi' hd'.le
  | path p q γ =>
    obtain ⟨hp,hq,s,t,hs,ht,hs',ht',hj⟩ := hi
    have he := raw_units A ρ p q d X Y hR hs ht hs' ht' hp hq hd m hm ha hj
    exact ((div_le_iff₀ (mul_pos hd' hc)).mp he).trans_eq (mul_comm _ _)

theorem word_bound [Nonempty I] (ha : 0 < a) (hR : 1 ≤ R) (hd : 0 < d) (hm : 0 < m)
    (X : ℕ → Frame I) (s : List (Step M I)) (hs : testedWord A ρ d m a R J X s) :
    a * expense (Step.actual A ρ d (m*d)) (copies d ∘ X) s ≤
      s.length*((d:ℝ)*Fintype.card I*perMode d m a R J) := by
  induction s with
  | nil => simp [expense]
  | cons i s ih =>
    have h₁ := letter_bound A ρ d m a R J ha hR hd hm _ _ _ hs.1
    have h₂ := ih hs.2
    simp only [expense,Function.comp_apply,List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith only [h₁,h₂]

end
end ZilberPink.GramLeak
