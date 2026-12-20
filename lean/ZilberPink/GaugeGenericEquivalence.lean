import ZilberPink.GaugeGenericPair

/-!
# One independent pair determines invariant equivalence on the whole orbit
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace GaugeDescent

open MvPolynomial
variable {I : Type} [Fintype I]

def Generic (x : I → ℂ) (σ : ArithmeticAut) := Independent x 1 σ

theorem exists_generic (x : I → ℂ) : ∃ σ, Generic x σ := by
  obtain ⟨σ,h⟩ := independent_many x (fun _ : Unit => 1)
  exact ⟨σ,h ()⟩

/-- The two independent pairs need not involve a common
automorphism. A third conjugate is generic relative to both. -/
theorem Generic.invariant {x : I → ℂ} {σ : ArithmeticAut} (h : Generic x σ)
    {R : (I → ℂ) → (I → ℂ) → Prop} (he : Equivalence R)
    (hc : ∀ (τ : ArithmeticAut) u v, R u v → R (τ ∘ u) (τ ∘ v))
    (hr : R x (σ ∘ x)) (ρ : ArithmeticAut) : R x (ρ ∘ x) := by
  have hs (u v : ArithmeticAut) (k : Independent x u v) : R (u ∘ x) (v ∘ x) := by
    obtain ⟨η,hη,hη'⟩ := Independent.transfer h k
    rw [← hη,← hη']
    exact hc η _ _ hr
  obtain ⟨τ,hτ⟩ := independent_many x (fun b : Bool => cond b 1 ρ)
  exact he.trans (hs 1 τ (hτ true)) (he.symm (hs ρ τ (hτ false)))

end GaugeDescent
end
end ZilberPink.Coordinates
