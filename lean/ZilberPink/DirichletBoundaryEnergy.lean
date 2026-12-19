import ZilberPink.DirichletCollarLimit

/-!
# Convergence of the Dirichlet infimum on compact truncations

On a compact region with frontier of area zero, competitors
with the prescribed boundary values and global competitors
agreeing with the reference outside a smaller region have
the same infimum. The result applies to punctured planes
with any finite set of punctures, including the empty set.
-/

namespace ZilberPink.Energy.Dirichlet

open Hermitian Cut Filter MeasureTheory Set
open scoped Topology
noncomputable section

variable {F Ω : Type*} [Group F] [TopologicalSpace Ω] {r : ℕ}
    {X : FlatCover F Ω} {ρ : F →* Mat r} (K : FlatMetric X ρ) (D : Set ℂ)

def boundaryValues : Set ℝ := {e | ∃ H : Trial X ρ D, H.Boundary K ∧ H.energy = e}

def boundaryEnergy := sInf (boundaryValues K D)

theorem collarValues_subset : collarValues K D ⊆ boundaryValues K D := by
  rintro _ ⟨M,U,_,hu,he,rfl⟩
  exact ⟨restrict D M,fun p hp => he p fun h => hp.2 (hu h),energy_restrict D M⟩

theorem boundary_nonempty : (boundaryValues K D).Nonempty :=
  (collar_nonempty K D).mono (collarValues_subset K D)

variable {D} (hc : IsCompact D) (hs : D ⊆ X.base) (hn : volume (frontier D) = 0)

include hc in
theorem boundary_nonneg : 0 ≤ boundaryEnergy K D := by
  refine le_csInf (boundary_nonempty K D) ?_
  rintro e ⟨H,_,rfl⟩
  exact setIntegral_nonneg hc.isClosed.measurableSet H.baseDensity_nonneg

include hc hs hn in
theorem boundaryEnergy_eq : boundaryEnergy K D = collarEnergy K D := by
  have hl : ∀ e ∈ boundaryValues K D, collarEnergy K D ≤ e := by
    rintro _ ⟨H,hb,rfl⟩
    exact Trial.collar_le_energy hc hs hb hn
  refine le_antisymm (le_csInf (collar_nonempty K D) ?_) (le_csInf (boundary_nonempty K D) hl)
  exact fun _ he => csInf_le ⟨collarEnergy K D,hl⟩ (collarValues_subset K D he)

variable {K}

theorem Trial.energy_eq_of_minimum {H : Trial X ρ D} (hc : IsCompact D) (hs : D ⊆ X.base)
    (hn : volume (frontier D) = 0) (hb : H.Boundary K)
    (hm : ∀ M : FlatMetric X ρ, ∀ U : Set ℂ, IsCompact U → U ⊆ interior D →
      AgreesOutside M K U → H.energy ≤ M.total D) : H.energy = boundaryEnergy K D := by
  rw [boundaryEnergy_eq K hc hs hn]
  refine le_antisymm (le_csInf (collar_nonempty K D) ?_) (Trial.collar_le_energy hc hs hb hn)
  rintro e ⟨M,U,hU,hu,he,rfl⟩
  exact hm M U hU hu he

theorem boundaryEnergy_tendsto {P : Finset ℂ} (hP : X.base = (P : Set ℂ)ᶜ)
    (hi : IntegrableOn K.baseDensity X.base) {D : ℕ → Set ℂ} (h : Exhausts D X.base)
    (hn : ∀ n, volume (frontier (D n)) = 0) :
    Tendsto (fun n => boundaryEnergy K (D n)) atTop (𝓝 (16 * wholeEnergy X ρ)) :=
  (collarEnergy_tendsto hP hi h).congr' (.of_forall fun n =>
    (boundaryEnergy_eq K (h.compact n) (h.inside n) (hn n)).symm)

end
end ZilberPink.Energy.Dirichlet
