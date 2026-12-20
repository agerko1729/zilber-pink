import ZilberPink.AdjointMotionUniform

/-! Algebraicity, countability and finiteness tests on arbitrary families of paired representations. -/

namespace ZilberPink.AdjointMotion

open Set Function Matrix Coordinates Module
noncomputable section

variable {I G : Type} [Group G] {r s : ℕ}
    {R : Mat r → Mat s → Prop} {ρ : I → G →* Mat r} {τ : I → G →* Mat s}

def traces (ρ : I → G →* Mat r) (g : G) : Set ℂ := range fun i => (ρ i g).trace

theorem values_subset (h : ∀ i g, R (ρ i g) (τ i g)) (g : G) :
    traces τ g ⊆ ⋃ t ∈ univ.pi (fun j : Fin r => traces ρ (g^(j.val+1))), values R t := by
  rintro x ⟨i,rfl⟩
  refine mem_iUnion₂.mpr ⟨moments (ρ i g),?_,ρ i g,τ i g,h i g,rfl,rfl⟩
  exact fun j _ => ⟨i,congrArg Matrix.trace (map_pow (ρ i) g _)⟩

theorem FiniteAmbiguity.countable (hR : FiniteAmbiguity R) (h : ∀ i g, R (ρ i g) (τ i g))
    (hf : ∀ g, (traces ρ g).Countable) (g : G) : (traces τ g).Countable := by
  obtain ⟨_,hd⟩ := hR
  exact ((countable_univ_pi fun j : Fin r => hf (g^(j.val+1))).biUnion fun t _ => (hd t).1.countable).mono (values_subset h g)

theorem FiniteAmbiguity.finite (hR : FiniteAmbiguity R) (h : ∀ i g, R (ρ i g) (τ i g))
    (hf : ∀ g, (traces ρ g).Finite) (g : G) : (traces τ g).Finite := by
  obtain ⟨_,hd⟩ := hR
  exact ((Set.Finite.pi fun j : Fin r => hf (g^(j.val+1))).biUnion fun t _ => (hd t).1).subset (values_subset h g)

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {m : ℕ}
    {M : ProjectiveModel X m} {V : Variation M r} {hs : M.Smooth} {z : X}
    (D : V.MonodromySplit hs z) {μ : I → G →* Mat D.s} (h : ∀ i g, Paired D (ρ i g) (μ i g))

include h in
theorem algebraic_family_iff :
    (∀ i g, IsAlgebraic ℚ (ρ i g).trace) ↔ ∀ i g, IsAlgebraic ℚ (μ i g).trace := by
  constructor
  · intro ha i g
    refine moving_algebraic D.E ((V.rational_algebraicMonodromy z).det_ne (h i g).1) (h i g).2.2 fun j => ?_
    rw [moments,←map_pow]
    exact ha _ _
  intro ha i g
  refine original_algebraic D (h i g).1 (h i g).2.1 (h i g).2.2 fun j => ?_
  rw [moments,←map_pow]
  exact ha _ _

include h in
theorem countable_family_iff : (∀ g, (traces ρ g).Countable) ↔ ∀ g, (traces μ g).Countable :=
  ⟨(finite_moving D).countable h,(finite_original D).countable h⟩

include h in
theorem finite_family_iff : (∀ g, (traces ρ g).Finite) ↔ ∀ g, (traces μ g).Finite :=
  ⟨(finite_moving D).finite h,(finite_original D).finite h⟩

end
end ZilberPink.AdjointMotion
