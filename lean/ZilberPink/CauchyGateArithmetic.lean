import ZilberPink.CauchyGateSteps
import ZilberPink.CauchyGateClears

namespace ZilberPink.CauchyGate

open Set Function Filter
open scoped Topology
noncomputable section

open RiemannCover FrameTaylor ArithmeticFrame
variable {P : Finset ℂ} {n : ℕ} {M : Model P n} {G : Type} [Group G] [Finite G]
    {D : Deck M G} {h : M.IsArithmetic} (A : Frame D h)
    {T : Finset ℂ} (hT : ∀ t ∈ T, IsAlgebraic ℚ t)
include hT

/-- The clearing exponent is linear in total jet length and step count. -/
theorem product_denominator :
    ∃ (L : FieldOfConstants) (N : ℕ), NumberField L ∧ 0 < N ∧
      ∀ (I : Type) [Fintype I] [DecidableEq I] (ρ : G →* Equiv.Perm I)
        (s : List (Step M I)), (∀ a ∈ s, a.centers T) → ∀ d l,
        MatrixClears L N (2*(d+l)*s.length) (product A ρ d l s) := by
  obtain ⟨L,N,hL,hN,hA⟩ := A.transport_denominator hT
  refine ⟨L,N,hL,hN,fun I _ _ ρ s hs d l => MatrixClears.list s fun a ha => ?_⟩
  rcases a with e | ⟨x,y,γ⟩
  · exact MatrixClears.permutation _
  · exact hA I ρ x y (hs _ ha).1 (hs _ ha).2 d l

/-- The inverse has the same bound even for distant continuations. -/
theorem gate_denominator :
    ∃ (L : FieldOfConstants) (N : ℕ), NumberField L ∧ 0 < N ∧
      ∀ (I : Type) [Fintype I] [DecidableEq I] (ρ : G →* Equiv.Perm I)
        (s t : List (Step M I)), (∀ a ∈ s, a.centers T) → (∀ a ∈ t, a.centers T) →
        ∀ k, s.length ≤ k → t.length ≤ k → ∀ d l,
        let U := gate (product A ρ d l s) (product A ρ d l t)
        MatrixClears L N (6*(d+l)*k) U ∧ MatrixClears L N (6*(d+l)*k) U⁻¹ := by
  obtain ⟨L,N,hL,hN,hA⟩ := product_denominator A hT
  refine ⟨L,N,hL,hN,fun I _ _ ρ s t hs ht k hsk htk d l => ?_⟩
  rw [show 6*(d+l)*k = 3*(2*(d+l)*k) by ring]
  exact ((hA I ρ s hs d l).mono (Nat.mul_le_mul_left _ hsk)).doubled
    ((hA I ρ t ht d l).mono (Nat.mul_le_mul_left _ htk))

end
end ZilberPink.CauchyGate
