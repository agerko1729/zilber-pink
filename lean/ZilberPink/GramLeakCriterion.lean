import ZilberPink.GramLeakSpectral
import ZilberPink.GramLeakLetter

namespace ZilberPink.GramLeak

open Set Function Filter
open scoped Topology
noncomputable section

open CauchyGate RiemannCover FrameTaylor

/-- A finite-level criterion for approximate invariance. J controls
the prescribed-circle comparison and the relabeling costs. All
constants are independent of the states and the register size. -/
theorem invariance_bound {P : Finset ℂ} {K : Set ℂ} (hK : IsCompact K) (hP : K ⊆ PathCover.punctured P) :
    ∃ (δ : ℝ) (m : ℕ), 0 < δ ∧ 0 < m ∧
      ∀ (n : ℕ) (M : Model P n) [ConnectedSpace M.Ω] (G : Type) [Group G] [Finite G]
        (D : ArithmeticFrame.Deck M G) (h : M.IsArithmetic) (A : ArithmeticFrame.Frame D h) (k : ℕ),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] (ρ : G →* Equiv.Perm I)
        (s t : List (Step M I)), s.length ≤ k → t.length ≤ k →
        (∀ i ∈ s, i.short K δ) → (∀ i ∈ t, i.short K δ) → permutation t = (permutation s)⁻¹ →
        ∀ (d : ℕ) (a R J : ℝ), 0 < d → 0 < a → 1 ≤ R → 0 ≤ J →
        ∀ (X Y : ℕ → Frame I), X s.length = X 0 → Y t.length = X 0 → Y 0 = X 0 →
          testedWord A ρ d m a R J X s → testedWord A ρ d m a R J Y t →
          a*displacement (permutation s) (X 0) / Fintype.card I ≤
            3*k*perMode d m a R J + a*C + 2*a*tails (X 0) (cap d)/Fintype.card I := by
  obtain ⟨δ,m,hδ,hm,H⟩ := spectral_bound hK hP
  refine ⟨δ,m,hδ,hm,fun n M _ G _ _ D h A k => ?_⟩
  obtain ⟨C,hC,hA⟩ := H n M G D h A k
  refine ⟨C,hC,fun I _ _ _ ρ s t hs ht hsk htk he d a R J hd ha hR hJ X Y hx hy hy' hz hw => ?_⟩
  have hc : (0:ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos (α := I)
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have hl : 0 ≤ Real.log (4*R) := Real.log_nonneg (by linarith)
  have hp : 0 ≤ perMode d m a R J := by unfold perMode;positivity
  have hb := mul_le_mul_of_nonneg_left (hA I ρ s t hs ht hsk htk he d (X 0)
    (copies d ∘ X) (copies d ∘ Y) rfl (congrArg (copies d) hx) (congrArg (copies d) hy)
    (congrArg (copies d) hy')) ha.le
  have h₁ := (word_bound A ρ d m a R J ha hR hd hm X s hz).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) (by positivity))
  have h₂ := (word_bound A ρ d m a R J ha hR hd hm Y t hw).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht) (by positivity))
  simp only [Modes,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] at hb
  apply (div_le_iff₀ hc).mpr
  rw [add_mul,div_mul_cancel₀ _ hc.ne']
  apply le_of_mul_le_mul_left _ hd'
  linarith only [h₁,h₂,hb]

end
end ZilberPink.GramLeak
