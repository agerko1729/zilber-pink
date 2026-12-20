import ZilberPink.ScottLogActs

/-! The moving Lie circuit controls ordinary complex traces in the original representation. -/

namespace ZilberPink.ScottLog

open Matrix Coordinates Fuchsian.Physical GroupRigidity
noncomputable section

variable {r : ℕ}

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {m : ℕ}
    {M : ProjectiveModel X m} {V : Variation M r} {hs : M.Smooth} {z : X} (D : V.MonodromySplit hs z)
variable {G : Type} [Group G] {n : ℕ} {b : Fin n → G} (c : Scott.Circuit b)
    (ρ : G →* Mat D.s) (hρ : ∀ g, ρ g ∈ D.E.bracketGroup)
    (τ : G →* Mat r) (hτ : ∀ g, τ g ∈ V.algebraicMonodromy z)
    (hsim : ∀ g, D.E.Acts (τ g) (ρ g))

include c hρ hτ hsim in
theorem algebraic_trace (hk : ∀ x, (∀ g, (ρ g).mulVec x = x) → x = 0)
    (hr : ∑ i, (ρ (b i)-1).rank ≤ 2 * D.s)
    (hl : ∀ i, ∃ B : Mat D.s, B.det ≠ 0 ∧ (∀ j k, IsAlgebraic ℚ (B j k)) ∧ Similar (ρ (b i)) B)
    (g : G) : IsAlgebraic ℚ (τ g).trace := by
  apply ArithmeticDerivation.detects
  intro δ
  obtain ⟨u,hu,he⟩ := cocycle D ρ hρ δ
  have hi (i) : ∃ x, u (b i) = x - (ρ (b i)).mulVec x := by
    obtain ⟨B,hB,ha,hs⟩ := hl i
    obtain ⟨L,hL⟩ := local_coboundary δ hs hB ha
    exact project_coboundary D (hρ (b i)) ((hu _).trans hL)
  obtain ⟨x,hx⟩ := c.coboundary ρ u he hk (dual_fixed_zero D ρ hρ hk) hr hi
  have hd := (V.rational_algebraicMonodromy z).det_ne (hτ g)
  refine trace_killed δ (B:=D.E.asMatrix ℂ x) hd ?_
  rw [log_acts_value δ D (hsim g) (hτ g) (hρ g).1 (hu g),hx,map_sub,
    hsim g x,mul_assoc,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd),mul_one]

end
end ZilberPink.ScottLog
