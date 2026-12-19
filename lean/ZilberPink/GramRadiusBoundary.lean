import ZilberPink.GramRadiusDensity
import ZilberPink.DirichletBoundaryEnergy

namespace ZilberPink.GramRadius

open Set Function Filter
open scoped Topology
noncomputable section

open Energy Energy.Hermitian Energy.Dirichlet MeasureTheory Metric
variable {Ω G : Type} [TopologicalSpace Ω] [Group G] {C : FlatCover G Ω} {r : ℕ}
    {ρ : G →* Mat r} (K : FlatMetric C ρ) {D : Set ℂ}

/-- The Dirichlet infimum in a compact region with the energy
of the prescribed field outside that region. -/
def boundaryCost (D : Set ℂ) := boundaryEnergy K D + K.total (C.base \ D)

theorem boundary_mem (hi : IntegrableOn K.baseDensity C.base) (hd : IsCompact D) (hD : D ⊆ C.base)
    (hn : volume (frontier D) = 0) {S : Set ℝ} (hs : IsClosed S)
    (h : ∀ H : FlatMetric C ρ, IntegrableOn H.baseDensity C.base →
      AgreesOutside H K (interior D) → H.total C.base ∈ S) : boundaryCost K D ∈ S := by
  let A := (fun t => t+K.total (C.base \ D)) ⁻¹' S
  have hA : IsClosed A := hs.preimage (continuous_id.add continuous_const)
  have hb : BddBelow (collarValues K D) := by
    refine ⟨0,?_⟩
    rintro _ ⟨H,_,_,_,_,rfl⟩
    exact integral_nonneg H.baseDensity_nonneg
  have he : collarValues K D ⊆ A := by
    rintro _ ⟨H,U,_,hu,hk,rfl⟩
    obtain ⟨hi',he⟩ := hk.whole (hu.trans interior_subset) hd hD hi
    change H.total D+K.total (C.base \ D) ∈ S
    rw [← he]
    exact h H hi' (hk.mono hu)
  rw [boundaryCost,boundaryEnergy_eq K hd hD hn]
  exact closure_minimal he hA (csInf_mem_closure (collar_nonempty K D) hb)

theorem center_mem (A : Disk) (j : ℕ) : A.center ∈ (shrink A j).region := by
  rw [shrink_region]
  exact mem_closedBall_self (div_nonneg A.pos.le (by positivity))

theorem control_agrees {H : FlatMetric C ρ} {A : Disk} {j : ℕ} {c : ℝ}
    (h : Control K A j c) (hs : (shrink A j).region ⊆ Dᶜ) (he : AgreesOutside H K D) : Control H A j c := by
  intro L B hB z hz
  have hu (q) (hq : q ∈ (shrink A j).region) : H.value (L.lift q) = K.value (L.lift q) := by
    apply he
    change (C.proj (L.lift q)).val ∉ D
    rw [L.proj _ (shrink_subset A j hq)]
    exact hs hq
  rw [potential,potential,hu _ hz,hu _ (center_mem A j)]
  exact h L B hB z hz

end
end ZilberPink.GramRadius
