import Mathlib.Topology.Connected.PathConnected
import ZilberPink.RealLieArc
import ZilberPink.RealOrbit

namespace ZilberPink.Coordinates

variable {r : ℕ} {G : Set (Mat r)} {a : Fin r → ℤ} {A B : Mat r}

theorem exp_mem_parabolic (hA : A ∈ parabolicSpace a B) :
    NormedSpace.exp A ∈ parabolicSpace a B := by
  let P := parabolicSpace a B
  have h₁ : (1 : Mat r) ∈ P := by
    intro p v hv
    rwa [Matrix.one_mulVec]
  have hm (C D : Mat r) (hC : C ∈ P) (hD : D ∈ P) : C * D ∈ P := by
    intro p v hv
    rw [← Matrix.mulVec_mulVec]
    exact hC p _ (hD p v hv)
  exact NormedSpace.exp_mem (R := ℂ) (s := P.toSubalgebra h₁ hm)
    P.closed_of_finiteDimensional hA

theorem step_exp_mul (hA : A ∈ parabolicSpace a B) (p : ℤ) :
    step a (NormedSpace.exp A * B) p = step a B p := by
  have hp := exp_mem_parabolic hA
  have hn := exp_mem_parabolic ((parabolicSpace a B).neg_mem hA)
  have he : NormedSpace.exp A * NormedSpace.exp (-A) = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl A).neg_right, add_neg_cancel,
      NormedSpace.exp_zero]
  apply Set.Subset.antisymm
  · rintro _ ⟨v, hv, rfl⟩
    rw [← Matrix.mulVec_mulVec]
    exact hp p _ ⟨v, hv, rfl⟩
  · intro v hv
    obtain ⟨w, hw, hew⟩ := hn p v hv
    exact ⟨w, hw, by rw [← Matrix.mulVec_mulVec, hew, Matrix.mulVec_mulVec, he, Matrix.one_mulVec]⟩

/-- Matrices joined to the identity by paths of real elements of the group. -/
def realIdentityGroup (G : Set (Mat r)) : Set (Mat r) :=
  {T | JoinedIn {A | A ∈ G ∧ A.map (starRingEnd ℂ) = A} 1 T}

theorem realIdentityGroup_subset : realIdentityGroup G ⊆ G :=
  fun _ h => (JoinedIn.target_mem h).1

open scoped Matrix.Norms.Frobenius in
theorem RationalGroup.exp_mem_realIdentityGroup (hG : RationalGroup G)
    (hA : A ∈ realLieSpace hG) : NormedSpace.exp A ∈ realIdentityGroup G := by
  have hc : Continuous (expFlow A) :=
    NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
  refine JoinedIn.ofLine hc.continuousOn (expFlow_zero A) (by simp [expFlow]) ?_
  rintro _ ⟨t, _, rfl⟩
  exact ⟨hG.expFlow_mem hA.1 t, expFlow_real hA.2 t⟩

end ZilberPink.Coordinates
