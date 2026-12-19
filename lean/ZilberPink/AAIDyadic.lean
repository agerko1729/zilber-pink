import ZilberPink.AAICompletion
import ZilberPink.MLTraceData
import ZilberPink.AAHCharacter

/-!
# Dyadic matrix representations of the completed group

The ordinary integer matrices determine the continuous representation
uniquely. Restriction commutes with both operations.
-/

namespace ZilberPink.Trace

open Set
noncomputable section

variable {G H : Type} [Group G] [Group H] {r : ℕ}
    (ρ : G →* Matrix (Fin r) (Fin r) ℤ)

def dyadic : Completion G →* Matrix (Fin r) (Fin r) ℚ_[2] :=
  (algebraMap ℤ_[2] ℚ_[2]).mapMatrix.toMonoidHom.comp (completedMatrices ρ)

theorem dyadic_continuous : Continuous (dyadic ρ) := by
  apply continuous_matrix
  intro i j
  exact continuous_subtype_val.comp ((completedMatrices_continuous ρ).matrix_elem i j)

@[simp] theorem dyadic_eta (g : G) : dyadic ρ (eta G g) = (ρ g).map (Int.castRingHom ℚ_[2]) := by
  change (completedMatrices ρ _).map (algebraMap ℤ_[2] ℚ_[2]) = _
  rw [completedMatrices_eta]
  ext i j
  exact map_intCast (algebraMap ℤ_[2] ℚ_[2]) _

theorem trace_dyadic (g : Completion G) :
    (dyadic ρ g).trace = algebraMap ℤ_[2] ℚ_[2] (dyadicCharacter ρ g) :=
  (map_sum (algebraMap ℤ_[2] ℚ_[2]) (fun i => completedMatrices ρ g i i) Finset.univ).symm

theorem dyadic_comp (u : H →* G) :
    dyadic (ρ.comp u) = (dyadic ρ).comp (completedMap u) := by
  apply MonoidHom.ext
  refine completed_ext (dyadic_continuous _) ((dyadic_continuous ρ).comp (completedMap_continuous u)) ?_
  intro g
  simp only [completedMap_eta, dyadic_eta, MonoidHom.comp_apply]

theorem range_dyadic : range (dyadic ρ) = closure (range fun g => (ρ g).map (Int.castRingHom ℚ_[2])) := by
  let T := range fun g => (ρ g).map (Int.castRingHom ℚ_[2])
  have hl : T ⊆ range (dyadic ρ) := by rintro _ ⟨g,rfl⟩; exact ⟨eta G g,dyadic_eta ρ g⟩
  refine Subset.antisymm ?_ (closure_minimal hl (isCompact_range (dyadic_continuous ρ)).isClosed)
  have hu : range (eta G) ⊆ (dyadic ρ) ⁻¹' closure T := by
    rintro _ ⟨g,rfl⟩
    exact subset_closure ⟨g, (dyadic_eta ρ g).symm⟩
  rintro _ ⟨x,rfl⟩
  exact closure_minimal hu (isClosed_closure.preimage (dyadic_continuous ρ)) (dense_eta G x)

theorem dyadic_separates (hs : Arithmetic.TraceSeparates (fun g => (ρ g).map (Int.castRingHom ℚ_[2]))) :
    Arithmetic.TraceSeparates (dyadic ρ) :=
  hs.of_dense (by rw [range_dyadic]; exact subset_closure) (range_dyadic ρ).subset

end
end ZilberPink.Trace
