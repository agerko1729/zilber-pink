import ZilberPink.ScalarOrbitReadings

/-! Uniform scalar criteria for the actual dyadic completion of an integral system. -/

namespace ZilberPink.ScalarOrbit

open Set Filter Function Arithmetic Trace
open scoped Topology
noncomputable section

variable {r : ℕ} {G Γ Y : Type} [Group G] [Group Γ] [Group Y] [TopologicalSpace Y]

variable (α : Γ →* MulAut (Completion G)) (hc : ∀ b, Continuous (α b))
    (ρ : G →* Matrix (Fin r) (Fin r) ℤ)

def completed : Table Γ G := fun m b w => red m (dyadicCharacter ρ (α b (eta G w)))

include hc in
theorem dyadic_criteria {S : Set G} (hg : Submonoid.closure S = ⊤) (hs : S.Finite) :
    Criteria (completed α ρ) S r (traceOrbit α (matrixTrace (dyadic ρ))).Finite
      (traceOrbit α (matrixTrace (dyadic ρ))).ncard := by
  let f := algebraMap ℤ_[2] ℚ_[2]
  have h : matrixTrace (dyadic ρ) = f ∘ traceFn (completedMatrices ρ) := funext (trace_dyadic ρ)
  obtain ⟨he,hn⟩ := map_orbit α f (fun _ _ he => Subtype.ext he) (traceFn (completedMatrices ρ))
  rw [h,he,hn]
  exact criteria α hc (completedMatrices ρ) (dyadicCharacter_continuous ρ) (eta G) (dense_eta G)
    hg hs (completed α ρ) (fun _ _ _ => rfl)

end
end ZilberPink.ScalarOrbit
