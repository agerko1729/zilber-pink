import ZilberPink.ScalarOrbitReadings

/-! Uniform scalar criteria for ordinary actions on integral characters. -/

namespace ZilberPink.ScalarOrbit

open Set Filter Function Arithmetic Trace
open scoped Topology
noncomputable section

variable {r : ℕ} {G Γ Y : Type} [Group G] [Group Γ] [Group Y] [TopologicalSpace Y]

variable (α : Γ →* MulAut G) (χ : G → ℤ)

def ordinary : Table Γ G := fun m b w => (χ (α b w) : ZMod (2^m))

theorem integer_criteria (ρ : G →* Matrix (Fin r) (Fin r) ℤ) (he : ∀ w, (ρ w).trace = χ w)
    {S : Set G} (hg : Submonoid.closure S = ⊤) (hs : S.Finite) :
    Criteria (ordinary α χ) S r (traceOrbit α χ).Finite (traceOrbit α χ).ncard := by
  letI : TopologicalSpace G := ⊥
  letI : DiscreteTopology G := ⟨rfl⟩
  let τ := (Int.castRingHom ℤ_[2]).mapMatrix.toMonoidHom.comp ρ
  have hu : traceFn τ = (Int.castRingHom ℤ_[2]) ∘ χ := by
    funext w
    change ((ρ w).map (Int.castRingHom ℤ_[2])).trace = (χ w:ℤ_[2])
    rw [←AddMonoidHom.map_trace,he]
    rfl
  have h := criteria α (fun _ => continuous_of_discreteTopology) τ continuous_of_discreteTopology
    (MonoidHom.id G) (show DenseRange (MonoidHom.id G) from surjective_id.denseRange)
    hg hs (ordinary α χ) (by
      intro m b w
      rw [hu]
      exact (map_intCast (red m) _).symm)
  obtain ⟨hf,hn⟩ := map_orbit α (Int.castRingHom ℤ_[2]) Int.cast_injective χ
  rwa [hu,hf,hn] at h

end
end ZilberPink.ScalarOrbit
