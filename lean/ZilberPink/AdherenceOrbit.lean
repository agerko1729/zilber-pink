import ZilberPink.AdherenceIsolation
import ZilberPink.AdherencePropagation
import ZilberPink.CharacterOpenImage
import ZilberPink.ParameterClopenCover

/-!
# Finite orbit at a generic complex parameter from the separated case
-/

namespace ZilberPink.ComplexGerms

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates

open Separation Energy.Characters

variable {d : ℕ} {S T U : Set (Vec d)} {x : Vec d}

/-- The continuity and orbit hypotheses are local. The trace at the
generic reference point need not itself satisfy a separation bound. -/
theorem finite_index_of_separated
    {B : Type} [TopologicalSpace B] [LocPathConnectedSpace B] {q : ℕ}
    (D : Family B q) (a : Vec d → (D.sheets ℤ).Total) (hc : ContinuousWithinAt a S x)
    (ha : ZerosAt S x) (hx : x ∈ S) (hu : U ∈ 𝓝 x) (hT : GenericOverAlgebraics T x) (hs : S ∩ U ⊆ T)
    (P : RestartCover S U)
    (ht : ∀ y ∈ S ∩ U, (∃ j, ¬ IsAlgebraic ℚ (y j)) → Nonempty (ApproachingTwists S y))
    (hf : ∀ᶠ y in 𝓝 x, y ∈ S ∩ U → SeparatedOn T y → (D.stabilizer (a y)).FiniteIndex) :
    (D.stabilizer (a x)).FiniteIndex := by
  have hi (y) (hy : y ∈ S ∩ U) (h : IsolatedBySlice S y) (j) : IsAlgebraic ℚ (y j) := by
    by_contra hn
    obtain ⟨R⟩ := ht y hy ⟨j,hn⟩
    exact R.not_isolated h
  have hy := ha.frequently_separated hx hu hT hs P hi
  letI := Equation.path_local (D.sheets ℤ).covering.isLocalHomeomorph
  have hj : ∀ᶠ y in 𝓝 x, y ∈ S → Joined (a x) (a y) :=
    eventually_nhdsWithin_iff.mp (hc ((IsOpen.pathComponent (a x)).mem_nhds (Joined.refl _)))
  obtain ⟨y,⟨h,h'⟩,hf,hj⟩ := (hy.and_eventually (hf.and hj)).exists
  rw [Subgroup.finiteIndex_iff,D.index_joined (hj h.1)]
  exact Subgroup.finiteIndex_iff.mp (hf h h')
end
end ZilberPink.ComplexGerms
