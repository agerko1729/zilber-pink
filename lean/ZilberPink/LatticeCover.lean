import Mathlib.Topology.Covering.Basic
import ZilberPink.ComplexPoints
import ZilberPink.Hodge

/-!
# The covering space of the integral lattice

The fiber over a point is read in that point's chosen marking.
Mathlib's coordinate change lists the source chart first, so its
indices reverse those of the variation's transition matrix.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Set
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r)

/-- Change from marking `j` to marking `i` on their overlap. -/
def latticeChange (i j x : X) (hi : x ∈ V.patch i) (hj : x ∈ V.patch j) :
    (Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ) where
  toFun := (V.change i j x).mulVec
  invFun := (V.change j i x).mulVec
  left_inv v := by
    rw [Matrix.mulVec_mulVec, V.cocycle j i j x hj hi hj, V.id_change j x hj, Matrix.one_mulVec]
  right_inv v := by
    rw [Matrix.mulVec_mulVec, V.cocycle i j i x hi hj hi, V.id_change i x hi, Matrix.one_mulVec]
  map_add' := Matrix.mulVec_add _
  map_smul' := Matrix.mulVec_smul _

@[simp]
theorem latticeChange_apply (i j x : X) (hi : x ∈ V.patch i) (hj : x ∈ V.patch j)
    (v : Fin r → ℤ) : V.latticeChange i j x hi hj v = (V.change i j x).mulVec v := rfl

theorem isOpen_latticePatch (i : X) : IsOpen (M.value ⁻¹' V.patch i) := by
  refine isOpen_iff_mem_nhds.mpr fun u hu => ?_
  exact (M.eventually_point_iff (M.value u) (fun z => M.value z ∈ V.patch i)).mpr
    (V.openPatch i (M.value u) hu)

/-- The bundle of lattices on the classical point space. -/
noncomputable def latticeCore : FiberBundleCore X M.Points (Fin r → ℤ) where
  baseSet i := M.value ⁻¹' V.patch i
  isOpen_baseSet := V.isOpen_latticePatch
  indexAt := M.value
  mem_baseSet_at u := V.covers (M.value u)
  coordChange i j u := (V.change j i (M.value u)).mulVec
  coordChange_self i u hu v := by
    rw [V.id_change i (M.value u) hu, Matrix.one_mulVec]
  continuousOn_coordChange i j p hp := by
    have hm : ∀ᶠ z in 𝓝 p.1, V.change j i (M.value z) = V.change j i (M.value p.1) :=
      (M.eventually_point_iff (M.value p.1) _).mpr
        (V.locallyConstant j i (M.value p.1) hp.1.2 hp.1.1)
    have hv : ∀ᶠ v in 𝓝 p.2, v = p.2 := by simp [nhds_discrete]
    apply ContinuousAt.continuousWithinAt
    apply Filter.EventuallyEq.continuousAt (y := (V.change j i (M.value p.1)).mulVec p.2)
    filter_upwards [continuousAt_fst.eventually hm, continuousAt_snd.eventually hv] with q hq hq'
    rw [hq, hq']
  coordChange_comp i j k u hu v := by
    rw [Matrix.mulVec_mulVec, V.cocycle k j i (M.value u) hu.2 hu.1.2 hu.1.1]

theorem lattice_isCoveringMap : IsCoveringMap V.latticeCore.proj :=
  FiberBundle.isCoveringMap

@[simp]
theorem latticeCore_coordChange (i j : X) (u : M.Points) (v : Fin r → ℤ) :
    V.latticeCore.coordChange i j u v = (V.change j i (M.value u)).mulVec v := rfl

theorem latticeCore_localTriv (i : X) (u : M.Points) (v : Fin r → ℤ) :
    V.latticeCore.localTriv i ⟨u, v⟩ =
      (u, (V.change i (M.value u) (M.value u)).mulVec v) := rfl

/-- Two trivializations of the same fiber element differ by the prescribed transition. -/
theorem latticeCore_transition (i j : X) (p : V.latticeCore.TotalSpace)
    (hi : M.value p.1 ∈ V.patch i) (hj : M.value p.1 ∈ V.patch j) :
    (V.latticeCore.localTriv i p).2 =
      (V.change i j (M.value p.1)).mulVec (V.latticeCore.localTriv j p).2 := by
  let x := M.value p.1
  let v : Fin r → ℤ := p.2
  change (V.change i x x).mulVec v = (V.change i j x).mulVec ((V.change j x x).mulVec v)
  rw [Matrix.mulVec_mulVec, V.cocycle i j x x hi hj (V.covers x)]

end ZilberPink.Coordinates.Variation
