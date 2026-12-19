import ZilberPink.CauchyGateLimits

namespace ZilberPink.CauchyGate

open Set Function Filter
open scoped Topology
noncomputable section

open RiemannCover FrameTaylor ArithmeticFrame
open scoped Matrix.Norms.L2Operator

def doubled {I : Type} (d : ℕ) (e : Equiv.Perm I) : Equiv.Perm (Modes I d ⊕ Modes I d) :=
  (modes I d e).sumCongr (modes I d e⁻¹)

theorem ideal_eq_perm {I : Type} [Fintype I] [DecidableEq I] (d : ℕ) (e : Equiv.Perm I) :
    ideal d e = Matrix.permMatrixHom (doubled d e) := by
  ext (i|i) (j|j) <;>
    simp [ideal,register,doubled,Matrix.permMatrixHom,Equiv.Perm.permMatrix,PEquiv.toMatrix]

/-- Convergence on the varying doubled mode spaces of every pair of
short words with inverse ideal permutations and bounded lengths. -/
theorem convergent_gates {P : Finset ℂ} {K : Set ℂ} (hK : IsCompact K) (hP : K ⊆ PathCover.punctured P) :
    ∃ (δ : ℝ) (m : ℕ), 0 < δ ∧ 0 < m ∧
      ∀ (n : ℕ) (M : Model P n) [ConnectedSpace M.Ω] (G : Type) [Group G] [Finite G]
        (D : Deck M G) (h : M.IsArithmetic) (A : Frame D h) (k : ℕ)
        (I : ℕ → Type) [∀ d, Fintype (I d)] [∀ d, DecidableEq (I d)] (ρ : ∀ d, G →* Equiv.Perm (I d))
        (s t : ∀ d, List (Step M (I d))),
        (∀ d, (s d).length ≤ k ∧ (t d).length ≤ k) →
        (∀ d, ∀ a ∈ s d, a.short K δ) → (∀ d, ∀ a ∈ t d, a.short K δ) →
        (∀ d, permutation (t d) = (permutation (s d))⁻¹) →
        let U := fun d => gate (product A (ρ d) d (m*d) (s d)) (product A (ρ d) d (m*d) (t d))
        Tendsto (fun d => ‖U d - ideal d (permutation (s d))‖) atTop (𝓝 0) ∧
        Tendsto (fun d => ‖(U d)⁻¹ - ideal d (permutation (t d))‖) atTop (𝓝 0) ∧
        Tendsto (fun d => Real.log ‖U d‖) atTop (𝓝 0) ∧
        Tendsto (fun d => Real.log ‖(U d)⁻¹‖) atTop (𝓝 0) := by
  obtain ⟨δ,m,hδ,hm,H⟩ := uniform_gates hK hP
  refine ⟨δ,m,hδ,hm,fun n M _ G _ _ D h A k I _ _ ρ s t hk hs ht he => ?_⟩
  obtain ⟨C,_,hC⟩ := H n M G D h A k
  exact limits (fun d => hC (I d) (ρ d) (s d) (t d) (hk d).1 (hk d).2 (hs d) (ht d) (he d) d)
    (fun d => Matrix.mul_nonsing_inv _ (by simp))

end
end ZilberPink.CauchyGate
