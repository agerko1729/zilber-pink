import ZilberPink.ArithmeticLocalPlot
import ZilberPink.DominatingSheet
import ZilberPink.OrdinaryLimit

/-!
# Bounded sheets at an arithmetic generic point

A parametrization of the point's arithmetic closure lets us
apply the criterion using generically open presentations.
-/

namespace ZilberPink.Coordinates

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}

namespace Variation

variable {r : ℕ} (V : Variation M r) {Y : Subvariety X} {x i : X}

/-- At the defining point of the arithmetic locus, the
bounded-sheet alternative requires no separate chart hypothesis. -/
theorem sheet_of_arithmeticClosure (hM : M.StableOverAlgebraics)
    (he : M.arithmeticClosure {x} = (Y : Set X)) (hi : x ∈ V.patch i)
    (hs : ∀ m k K, ∃ B : (V.tensorVariation m k).BoundedPresentation K, B.GenericallyOpenOver Y) :
    ∀ m k K, (V.tensorVariation m k).BoundedSheetAlternative Y i x K := by
  have hx : x ∈ (Y : Set X) := he ▸ M.subset_arithmeticClosure {x} (Set.mem_singleton x)
  obtain ⟨d, hp⟩ := hM.localPlot_arithmeticClosure x
  rw [he] at hp
  obtain ⟨P⟩ := hp
  intro m k K
  obtain ⟨B, ho⟩ := hs m k K
  exact B.boundedSheetAlternative ho rfl hx hi P

end Variation
end ZilberPink.Coordinates
