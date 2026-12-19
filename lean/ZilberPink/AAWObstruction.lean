import ZilberPink.AAWOrdinary
import ZilberPink.AlgebraicSlopeObstruction

/-!
# The unrestricted displacement hypothesis can fail

On the constant variation of algebraic slope it fails
already at a constant sequence in any proposed patch.
The comparison conditions concern the chosen variation.
-/

namespace ZilberPink.Coordinates.AlgebraicSlope

open Filter Set
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n d : ℕ} {M : ProjectiveModel X n}
    {x : X} {L : M.ImmersedPlot (whole X) x d} (D : (variation M).ArithmeticPatch L)

theorem not_hasDisplacedLie_constant (hM : M.StableOverAlgebraics)
    {I : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop) :
    ¬ D.HasDisplacedLie I u g (fun _ => x) := by
  letI := M.t1
  intro h
  let Z := ZilberPink.point x
  obtain ⟨E,_,hne,ht⟩ := M.generic_immersedPlot Z
  obtain ⟨y,hy,he⟩ := Set.not_subset.mp hne
  change y = x at hy
  subst y
  obtain ⟨T⟩ := ht x (mem_singleton _) he
  apply not_hasRepresentatives D hM T
  apply D.hasRepresentatives_of_low
  refine .of_forall fun w hw he _ => ?_
  change L.g (L.q w) = x at hw
  rw [hw] at he
  rw [← he]
  exact D.lowComparisonAt_of_constant hu h

theorem not_hasDisplacedPatches (hM : M.StableOverAlgebraics) {A : Set X} (hA : A.Nonempty) :
    ¬ (variation M).HasDisplacedPatches A := by
  intro h
  obtain ⟨x,hx⟩ := hA
  obtain ⟨d,L,D,hD⟩ := h x hx
  let I : Ultrafilter ℕ := Ultrafilter.of atTop
  have hI : (I : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hu : Tendsto id (I : Filter ℕ) atTop := tendsto_id.mono_left hI
  obtain ⟨g,hg,he⟩ := hD I id hI hu 0
  exact not_hasDisplacedLie_constant D hM ⟨hg.le,hu⟩ (he (fun _ => x) tendsto_const_nhds)

end ZilberPink.Coordinates.AlgebraicSlope
