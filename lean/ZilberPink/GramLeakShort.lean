import ZilberPink.GramLeakAccuracy

namespace ZilberPink.GramLeak

open Set Function Filter
open scoped Topology
noncomputable section

open CauchyGate RiemannCover FrameTaylor
open scoped Matrix.Norms.L2Operator

/-- A concrete bound on the discrepancy caused by using the Cauchy
gate in place of its ideal permutation. The positive singular-value
logarithms are averaged in the output dimension. -/
theorem short_gates {P : Finset ℂ} {K : Set ℂ} (hK : IsCompact K) (hP : K ⊆ PathCover.punctured P) :
    ∃ (δ : ℝ) (m : ℕ), 0 < δ ∧ 0 < m ∧
      ∀ (n : ℕ) (M : Model P n) [ConnectedSpace M.Ω] (G : Type) [Group G] [Finite G]
        (D : ArithmeticFrame.Deck M G) (h : M.IsArithmetic) (A : ArithmeticFrame.Frame D h) (k : ℕ),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (I : Type) [Fintype I] [DecidableEq I] (ρ : G →* Equiv.Perm I)
        (s t : List (Step M I)), s.length ≤ k → t.length ≤ k →
        (∀ a ∈ s, a.short K δ) → (∀ a ∈ t, a.short K δ) → permutation t = (permutation s)⁻¹ →
        ∀ (d : ℕ) (r : ℝ) (X : Frame (Modes I d ⊕ Modes I d)), ‖(X⁻¹).val‖ * ‖X.val‖ ≤ r^d →
          let U := gate (product A ρ d (m*d) s) (product A ρ d (m*d) t)
          let Y := permFrame d (permutation s) * X
          let b := Fintype.card (Modes I d ⊕ Modes I d) * (C*(r/2)^d)
          positive (relative U X Y) ≤ b ∧ positive (relative U⁻¹ Y X) ≤ b := by
  obtain ⟨δ,m,hδ,hm,H⟩ := uniform_gates hK hP
  refine ⟨δ,m,hδ,hm,fun n M _ G _ _ D h A k => ?_⟩
  obtain ⟨C,hC,hA⟩ := H n M G D h A k
  refine ⟨C-1,sub_nonneg.mpr hC,fun I _ _ ρ s t hs ht hsk htk he d r X hX => ?_⟩
  obtain ⟨hu,hv⟩ := hA I ρ s t hs ht hsk htk he d
  rw [he] at hv
  exact band_error (permFrame d (permutation s)) X hu hv hX

end
end ZilberPink.GramLeak
