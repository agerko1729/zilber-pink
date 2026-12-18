import ZilberPink.AlgebraicTransport

/-!
# Uniform finiteness of bounded tensor orbit loci

At a fixed bound, every selection stable under class steps is a union
of members of the same finite component cover. For fixed tensor powers
and a bound on the twisted pairing, this gives finitely many distinct
closed orbit loci even as the reference marking and vector vary.
-/

namespace ZilberPink.Coordinates.Variation

open Set Tensor Twist

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}

/-- All step-invariant selections come from one finite family. -/
theorem HasBoundedComponents.finite_selections {V : Variation M r}
    (h : V.HasBoundedComponents) (K : ℕ) :
    {A : Set (V.BoundedClass K) | ∀ p q, V.ClassStep K p q → p ∈ A → q ∈ A}.Finite := by
  obtain ⟨F, hc, hF⟩ := h K
  apply (F.finite_toSet.powerset.image Set.sUnion).subset
  intro A hA
  let G := {C : Set (V.BoundedClass K) | C ∈ F ∧ C ⊆ A}
  refine ⟨G, fun _ hC => hC.1, ?_⟩
  apply Set.Subset.antisymm
  · rintro p ⟨C, hC, hp⟩
    exact hC.2 hp
  · intro p hp
    obtain ⟨C, hC, hpC⟩ := hc p
    refine ⟨C, ⟨hC, ?_⟩, hpC⟩
    intro q hq
    have hr := (hF C hC).2 p hpC q hq
    clear hq
    induction hr with
    | refl => exact hp
    | tail _ ht ih => exact hA _ _ ht ih

variable (V : Variation M r)

/-- Orbit loci as the reference marking and integral vector vary,
with a common bound on the self-pairing of the projected vector. -/
def boundedOrbits (m k K : ℕ) : Set (Set X) :=
  {A | ∃ (i : X) (v : Word r m k → ℂ), IntegralVec v ∧ Supported V.weight v ∧
    (pairing (liftRep m k V.weight (V.Q i)) (proj m k V.weight v)
      (proj m k V.weight v)).re ≤ (K : ℝ) ∧ A = V.orbitLocus i v}

variable {m k : ℕ}

theorem finite_boundedOrbits (h : (V.tensorVariation m k).HasBoundedComponents) (K : ℕ) :
    (V.boundedOrbits m k K).Finite := by
  apply ((h.finite_selections K).image (fun A => BoundedClass.x '' A)).subset
  rintro _ ⟨i, v, hv, hs, hK, rfl⟩
  exact ⟨V.selected K i v, V.step_selected, (V.orbitLocus_eq_image hv hs hK).symm⟩

theorem isClosed_of_boundedOrbits (h : (V.tensorVariation m k).HasBoundedComponents)
    {K : ℕ} {A : Set X} (hA : A ∈ V.boundedOrbits m k K) : IsClosed A := by
  obtain ⟨i, v, hv, hs, hK, rfl⟩ := hA
  rw [V.orbitLocus_eq_image hv hs hK]
  exact h.isClosed_image _ V.step_selected

end ZilberPink.Coordinates.Variation
