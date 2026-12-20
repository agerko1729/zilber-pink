import ZilberPink.AdjointMeridianPowers

/-! Arithmeticity of rigid trace values with quasi-unipotent local transformations. -/

namespace ZilberPink.GroupRigidity

open Set Filter Function Matrix Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {m : ℕ}
    {M : ProjectiveModel X m} {V : Variation M r} {hs : M.Smooth} {z : X} (D : V.MonodromySplit hs z)
variable {G : Type} [Group G] {n : ℕ} {b : Fin n → G}

theorem algebraic_trace_of_powers (c : Scott.Circuit b) (ρ : G →* Mat D.s)
    (hρ : ∀ g, ρ g ∈ D.E.bracketGroup) (hk : ∀ x, (∀ g, (ρ g).mulVec x = x) → x = 0)
    (hr : ∑ i, (ρ (b i)-1).rank ≤ 2 * D.s)
    (hl : ∀ i, ∃ m : ℕ, 0 < m ∧ (ρ (b i)^m-1)^D.s = 0)
    (g : G) : IsAlgebraic ℚ (ρ g).trace := by
  apply ArithmeticDerivation.detects
  intro δ
  obtain ⟨u,hu,he⟩ := cocycle D ρ hρ δ
  have hi (i) : ∃ x, u (b i) = x - (ρ (b i)).mulVec x := by
    obtain ⟨m,hm,h⟩ := hl i
    rw [←map_pow] at h
    obtain ⟨L,hL⟩ := local_unipotent δ (hρ (b i^m)).1 h
    exact local_of_power ρ u he (b i) hm (project_coboundary D (hρ (b i^m)) ((hu _).trans hL))
  obtain ⟨x,hx⟩ := c.coboundary ρ u he hk (dual_fixed_zero D ρ hρ hk) hr hi
  refine trace_killed δ (B:=D.E.adjointMap ℂ x) (hρ g).1 ?_
  rw [←hu,hx,map_sub,adjoint_conjugate _ (hρ g)]

end
end ZilberPink.GroupRigidity
