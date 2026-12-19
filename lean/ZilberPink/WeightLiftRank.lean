import ZilberPink.HodgeProductRecovery
import ZilberPink.WeightLiftAction
import ZilberPink.WeightLiftParabolic
import ZilberPink.MXSlots

/-!
# Exact orbit dimension after tensoring and retaining the second factor

The joint torus acts simultaneously on both factors. Its
differential on the supplemented tensor product detects the
filtration on its Lie algebra. This gives the same orbit
dimension as the direct sum of the two endomorphism variations.
-/

namespace ZilberPink.Coordinates

noncomputable section
open HodgeSum HodgeProduct
open scoped Matrix.Norms.Elementwise
variable {r s : ℕ}

namespace HodgeProduct

theorem pairDifferential_mem {a : Fin r → ℤ} {b : Fin s → ℤ}
    {A : Mat r} {B : Mat s} (hs : 0 < s) (hA : A.det ≠ 0) (hB : B.det ≠ 0) (X : Mat r) (Y : Mat s) :
    pairDifferential X Y ∈ parabolic (Fin.append (label a b) b) (block (box A B) B) ↔
      block X Y ∈ parabolic (Fin.append a b) (block A B) := by
  rw [pairDifferential,block_mem_parabolic,block_mem_parabolic]
  by_cases hy : Y ∈ parabolic b B
  · rw [box_mem_parabolic_iff a b hs hA hB X Y hy]
  · simp [hy]

end HodgeProduct

namespace Variation

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (W : Variation M s) (hw : V.weight = 0)

theorem pairedTensor_pointOrbitRank (hs : 0 < s) (x : X) :
    (V.pairedTensor W hw).pointOrbitRank x = (V.endomorphisms.directSum W.endomorphisms rfl).pointOrbitRank x := by
  let U := V.pairedTensor W hw
  let L := JointFrame.single V.weight V.label (V.H x x) (V.polarized x x (V.covers x)).basis
  let R := JointFrame.single W.weight W.label (W.H x x) (W.polarized x x (W.covers x)).basis
  let J := L.plus R
  have he : (V.endomorphisms.directSum W.endomorphisms rfl).pointOrbitRank x = J.orbitRank := J.endOrbitRank
  rw [he]
  have ht (z : ℂ) (hz : z ≠ 0) : pairAction (J.torus z) = torusOperator U.weight U.label (U.H x x) z := by
    rw [V.pairedTensor_torus W hw (U.covers x) hz]
    exact pairAction_block _ _
  have hm : (lieSpace (rational_torusHull J.torus_ne)).map (fderiv ℂ pairAction 1).toLinearMap = U.pointLieSpace x :=
    (pairAction_regular L R).map_lieSpace_torusHull J.torus_ne (U.polarized _ _ (U.covers x)).basis ht
  change Filtered.rank _ (U.pointLieSpace x) = _
  rw [← hm]
  apply Filtered.rank_map_of_iff
  intro T hT
  obtain ⟨A,_,B,_,rfl⟩ := J.lie_subset_blocks (fun _ h => (J.hull_le h).2) hT
  change fderiv ℂ pairAction 1 (block A B) ∈ parabolic _ _ ↔ block A B ∈ parabolic _ _
  rw [pairAction_derivative L R]
  exact pairDifferential_mem hs (V.polarized x x (V.covers x)).basis (W.polarized x x (W.covers x)).basis A B

theorem pairedTensor_orbit [IrreducibleSpace X] (hs : 0 < s) (Z : Subvariety X) :
    (V.pairedTensor W hw).data.a Z = (V.endomorphisms.directSum W.endomorphisms rfl).data.a Z := by
  have he := (V.pairedTensor W hw).domain_isGreatest Z
  rw [funext (V.pairedTensor_pointOrbitRank W hw hs)] at he
  exact he.unique ((V.endomorphisms.directSum W.endomorphisms rfl).domain_isGreatest Z)

end Variation
end
end ZilberPink.Coordinates
