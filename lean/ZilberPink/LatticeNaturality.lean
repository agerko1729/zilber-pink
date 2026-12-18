import ZilberPink.LatticeRecovery
import ZilberPink.LatticeTransport

/-!
# Parallel transport in the original lattice covering

The homeomorphism to the reconstructed covering takes each lift
to the lift with the corresponding initial coordinates.
-/

namespace ZilberPink.Coordinates.LatticeAtlas

open Bundle

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {E : M.Points → Type*} [∀ x, AddCommGroup (E x)]
    [TopologicalSpace (TotalSpace (Fin r → ℤ) E)] (L : LatticeAtlas M r E) (D : L.HodgeData)
    {x y : M.Points} (γ : Path x y) (v : E x)

theorem totalHomeomorph_liftPath :
    L.totalHomeomorph D ∘ L.isCoveringMap.liftPath γ ⟨x, v⟩ γ.source =
      (L.variation D).latticeLift γ (L.selfCoordinates x v) := by
  let Γ := L.isCoveringMap.liftPath γ ⟨x, v⟩ γ.source
  apply ((L.variation D).lattice_isCoveringMap.eq_liftPath_iff _).mpr
  refine ⟨(L.totalHomeomorph D).continuous.comp Γ.continuous, ?_, ?_⟩
  · exact L.isCoveringMap.liftPath_lifts γ ⟨x, v⟩ γ.source
  · exact congrArg (L.totalHomeomorph D) (L.isCoveringMap.liftPath_zero γ ⟨x, v⟩ γ.source)

/-- Monodromy of the given covering agrees with the integral
transport of the reconstructed variation in the endpoint markings. -/
theorem totalHomeomorph_monodromy :
    L.totalHomeomorph D (L.isCoveringMap.monodromy (.mk γ) ⟨⟨x, v⟩, rfl⟩).val =
      ⟨y, (L.variation D).latticeTransport γ (L.selfCoordinates x v)⟩ := by
  refine (congrFun (L.totalHomeomorph_liftPath D γ v) 1).trans ?_
  exact congrArg Subtype.val ((L.variation D).latticeTransport_monodromy γ (L.selfCoordinates x v)).symm

end ZilberPink.Coordinates.LatticeAtlas
