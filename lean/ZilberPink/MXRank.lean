import ZilberPink.MXAction
import ZilberPink.ARTorusHull
import ZilberPink.EARank

/-!
# Orbit dimension of the simultaneous point group

On the diagonal blocks, the differential of the endomorphism
representation reflects every summand's parabolic. Its image
on the joint Lie algebra is the full Lie algebra of the pure
weight-zero structure.
-/

namespace ZilberPink.Coordinates.JointFrame

open Set HodgeSum
open scoped Matrix.Norms.Elementwise

variable {r u : ℕ} (J : JointFrame r u)

theorem hull_le : torusHull J.torus ⊆ J.blockGroup :=
  torusHull_le J.rational_blockGroup fun z hz => ⟨J.torus_ne z hz, J.torus_blocks z⟩

theorem image_torusHull : J.action '' torusHull J.torus = pointGroup 0 J.endLabel J.endBasis :=
  (J.regularHom J.hull_le).image_torusHull J.torus_ne J.endBasis_ne J.action_torus

theorem map_lieSpace :
    (lieSpace (rational_torusHull J.torus_ne)).map (fderiv ℂ J.action 1).toLinearMap =
      lieSpace (rational_pointGroup 0 J.endLabel J.endBasis J.endBasis_ne) :=
  (J.regularHom J.hull_le).map_lieSpace_torusHull J.torus_ne J.endBasis_ne J.action_torus

def ad (X : Mat r) : Mat u := J.pair X 1 - J.pair 1 X

theorem derivative (X : Mat r) : fderiv ℂ J.action 1 X = J.ad X := by
  let L : Mat r →L[ℂ] Mat r →L[ℂ] Mat u := LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp J.pairLinear)
  exact deriv_bilinear_inverse L X

theorem ad_mem_parabolic_iff {X : Mat r} (hx : X ∈ J.blocks) :
    J.ad X ∈ parabolic J.endLabel J.endBasis ↔ X ∈ parabolic J.label J.basis := by
  induction J with
  | single _ a B h => exact EndHodge.ad_mem_parabolic_iff h X
  | @plus r s u v L R hl hr =>
    obtain ⟨A, hA, B, hB, rfl⟩ := hx
    have he : (L.plus R).ad (block A B) = block (L.ad A) (R.ad B) := by
      rw [ad, ← block_one (r := r) (s := s) (R := ℂ), pair_block, pair_block, block_sub]
      rfl
    rw [he, label, basis, endLabel, endBasis, block_mem_parabolic, block_mem_parabolic, hl hA, hr hB]

/-- Joint orbit dimension at the original weights. -/
noncomputable def orbitRank : ℤ :=
  Filtered.rank (parabolicSpace J.label J.basis) (lieSpace (rational_torusHull J.torus_ne))

theorem endOrbitRank :
    Filtered.rank (parabolicSpace J.endLabel J.endBasis)
      (lieSpace (rational_pointGroup 0 J.endLabel J.endBasis J.endBasis_ne)) = J.orbitRank := by
  rw [← J.map_lieSpace]
  apply Filtered.rank_map_of_iff
  intro X hx
  change fderiv ℂ J.action 1 X ∈ parabolic _ _ ↔ X ∈ parabolic _ _
  rw [J.derivative X]
  exact J.ad_mem_parabolic_iff (J.lie_subset_blocks (fun _ h => (J.hull_le h).2) hx)

end ZilberPink.Coordinates.JointFrame
