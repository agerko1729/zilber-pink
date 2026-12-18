import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.VectorBundle.Basic

/-!
# Integral changes of lattice coordinates

Use topological bundle trivializations whose fiber maps are linear
over the integers. On an overlap the change from the second chart
to the first is a matrix. Its columns vary continuously in a
discrete space and there are only finitely many columns.
-/

namespace ZilberPink.LatticeChanges

open Bundle Filter
open scoped Topology

variable {B : Type*} [TopologicalSpace B] {r : ℕ} {E : B → Type*}
    [∀ x, AddCommGroup (E x)] [TopologicalSpace (TotalSpace (Fin r → ℤ) E)]
    (i j k : Trivialization (Fin r → ℤ) (π (Fin r → ℤ) E))
    [i.IsLinear ℤ] [j.IsLinear ℤ] [k.IsLinear ℤ] {x : B}

/-- The matrix taking coordinates in chart `j` to chart `i`.
The bundle coordinate change is extended by the identity off
the overlap. -/
noncomputable def change (x : B) : Matrix (Fin r) (Fin r) ℤ :=
  LinearMap.toMatrix' (j.coordChangeL ℤ i x).toLinearEquiv.toLinearMap

theorem change_mulVec (hi : x ∈ i.baseSet) (hj : x ∈ j.baseSet) (v : Fin r → ℤ) :
    (change i j x).mulVec v = j.coordChange i x v := by
  rw [change, LinearMap.toMatrix'_mulVec]
  exact j.coordChangeL_apply' i ⟨hj, hi⟩ v

/-- The matrix transports the coordinates of the same fiber element. -/
theorem change_coordinates (hi : x ∈ i.baseSet) (hj : x ∈ j.baseSet) (v : E x) :
    (change i j x).mulVec (j.linearEquivAt ℤ x hj v) = i.linearEquivAt ℤ x hi v := by
  rw [change_mulVec i j hi hj]
  exact j.coordChange_apply_snd i (p := ⟨x, v⟩) hj

theorem id_change (hi : x ∈ i.baseSet) : change i i x = 1 := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  rw [change_mulVec i i hi hi, i.coordChange_same_apply hi, Matrix.one_mulVec]

theorem cocycle (hi : x ∈ i.baseSet) (hj : x ∈ j.baseSet) (hk : x ∈ k.baseSet) :
    change i j x * change j k x = change i k x := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  rw [← Matrix.mulVec_mulVec, change_mulVec i j hi hj, change_mulVec j k hj hk,
    change_mulVec i k hi hk]
  exact k.coordChange_coordChange j i hk hj v

omit [∀ x, AddCommGroup (E x)] [i.IsLinear ℤ] [j.IsLinear ℤ] in
private theorem eventually_coordChange (hi : x ∈ i.baseSet) (hj : x ∈ j.baseSet) (v : Fin r → ℤ) :
    ∀ᶠ y in 𝓝 x, j.coordChange i y v = j.coordChange i x v := by
  have hm : j.toOpenPartialHomeomorph.symm (x, v) ∈ i.source := by
    rwa [i.mem_source, j.proj_symm_apply' hj]
  have hc : ContinuousAt (fun y => j.coordChange i y v) x :=
    ((i.toOpenPartialHomeomorph.continuousAt hm).comp (f := fun y => j.toOpenPartialHomeomorph.symm (y, v))
      (j.continuousAt_symm_prodMk_left hj)).snd
  exact hc.preimage_mem_nhds ((isOpen_discrete {j.coordChange i x v}).mem_nhds (Set.mem_singleton _))

/-- Local constancy follows from discreteness and finite rank.
No regularity of the total space beyond the trivializations is used. -/
theorem locallyConstant (hi : x ∈ i.baseSet) (hj : x ∈ j.baseSet) :
    ∀ᶠ y in 𝓝 x, change i j y = change i j x := by
  have hc := eventually_all.mpr fun a : Fin r =>
    eventually_coordChange i j hi hj (Pi.single a 1)
  filter_upwards [i.open_baseSet.mem_nhds hi, j.open_baseSet.mem_nhds hj, hc] with y hi' hj' h
  apply Matrix.ext_of_mulVec_single
  intro a
  rw [change_mulVec i j hi' hj', change_mulVec i j hi hj]
  exact h a

end ZilberPink.LatticeChanges
