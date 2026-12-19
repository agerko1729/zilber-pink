import ZilberPink.MXRank
import ZilberPink.TRAdjoint

/-!
# Parabolic strictness on a simultaneous list

On operators supported in the individual diagonal blocks,
conjugation by the joint torus is independent of the pure
weights. The same projector selects the negative adjoint
weights before and after a compatible representation.
-/

namespace ZilberPink.Coordinates.JointFrame

open HodgeSum
open scoped Matrix.Norms.Elementwise

variable {r u s : ℕ} (J : JointFrame r u)

theorem adjoint_eq {z : ℂ} (hz : z ≠ 0) {X : Mat r} (hx : X ∈ J.blocks) :
    sandwich (J.torus z) (J.torus z⁻¹) X = adjointAction 0 J.label J.basis z X := by
  induction J with
  | single w a B hB =>
    change adjointAction w a B z X = adjointAction 0 a B z X
    have hu := isUnit_iff_ne_zero.mpr hB
    apply sandwich_inj hu
    ext i j
    rw [adjoint_entry _ _ _ hu hz, adjoint_entry _ _ _ hu hz]
  | plus L R hl hr =>
    obtain ⟨A, hA, B, hB, rfl⟩ := hx
    simp only [torus, label, basis, adjointAction, torus_block _ _ _ L.basis_ne R.basis_ne]
    change block _ _ * block A B * block _ _ = block _ _ * block A B * block _ _
    simp only [block_mul]
    exact congrArg₂ block (hl hA) (hr hB)

theorem adjoint_at_one {z : ℂ} (hz : z ≠ 0) : sandwich (J.torus z) (J.torus z⁻¹) 1 = 1 := by
  rw [J.adjoint_eq hz J.one_blocks, adjoint_one _ _ _ (isUnit_iff_ne_zero.mpr J.basis_ne) hz]

theorem negative_mem_hull (D : Weights J.label) {X : Mat r} (hx : X ∈ lieSpace (rational_torusHull J.torus_ne)) :
    negative 0 J.basis D X ∈ lieSpace (rational_torusHull J.torus_ne) := by
  rw [negative_apply]
  apply Submodule.sum_mem
  intro k _
  apply Submodule.smul_mem
  rw [← J.adjoint_eq (D.valid k) (J.lie_subset_blocks (fun _ h => (J.hull_le h).2) hx)]
  exact (rational_torusHull J.torus_ne).sandwich_lie (mem_torusHull _ (D.valid k))
    (mem_torusHull _ (inv_ne_zero (D.valid k))) (J.adjoint_at_one (D.valid k)) hx

variable {w : ℤ} {a : Fin s → ℤ} {B : Mat s} {φ : Mat r → Mat s}
    (h : RegularHom (torusHull J.torus) φ) (hB : B.det ≠ 0)
    (ht : ∀ z ≠ 0, φ (J.torus z) = torusOperator w a B z)
include h ht

theorem derivative_adjoint {X : Mat r} (hx : X ∈ lie (torusHull J.torus)) {z : ℂ} (hz : z ≠ 0) :
    fderiv ℂ φ 1 (adjointAction 0 J.label J.basis z X) = adjointAction w a B z (fderiv ℂ φ 1 X) := by
  have he := h.derivative_sandwich (rational_torusHull J.torus_ne) (mem_torusHull _ hz)
    (mem_torusHull _ (inv_ne_zero hz)) (J.adjoint_at_one hz) hx
  rwa [J.adjoint_eq hz (J.lie_subset_blocks (fun _ h' => (J.hull_le h').2) hx),
    ht z hz, ht _ (inv_ne_zero hz)] at he

include hB

theorem filtered_strict :
    Filtered.Strict (fderiv ℂ φ 1).toLinearMap (parabolicSpace J.label J.basis)
      (parabolicSpace a B) (lieSpace (rational_torusHull J.torus_ne)) := by
  obtain ⟨W⟩ := exists_weights (Fin.append J.label a)
  let D : Weights J.label := ⟨W.n, W.z, W.c, W.valid, fun i j => by
    simpa only [Fin.append_left] using W.cutoff (Fin.castAdd s i) (Fin.castAdd s j)⟩
  let E : Weights a := ⟨W.n, W.z, W.c, W.valid, fun i j => by
    simpa only [Fin.append_right] using W.cutoff (Fin.natAdd r i) (Fin.natAdd r j)⟩
  let L := (fderiv ℂ φ 1).toLinearMap
  let S := negative 0 J.basis D
  let T := negative w B E
  let U := lieSpace (rational_torusHull J.torus_ne)
  have he (X) (hx : X ∈ U) : L (S X) = T (L X) := by
    simp only [S, T, negative_apply, map_sum, map_smul]
    exact Finset.sum_congr rfl fun i _ =>
      congrArg (W.c i • ·) (J.derivative_adjoint h ht hx (W.valid i))
  rw [← negative_ker (w := 0) D J.basis_ne, ← negative_ker (w := w) E hB]
  change (U ⊓ S.ker).map L = U.map L ⊓ T.ker
  apply le_antisymm
  · rintro _ ⟨X, ⟨hx, hs⟩, rfl⟩
    refine ⟨⟨_, hx, rfl⟩, ?_⟩
    change T (L X) = 0
    rw [← he X hx, show S X = 0 from hs, map_zero]
  · rintro _ ⟨⟨X, hx, rfl⟩, hk⟩
    refine ⟨X - S X, ⟨U.sub_mem hx (J.negative_mem_hull D hx), ?_⟩, ?_⟩
    · change S (X - S X) = 0
      rw [map_sub, show S (S X) = S X from negative_idempotent 0 J.basis D
        (isUnit_iff_ne_zero.mpr J.basis_ne) X, sub_self]
    · rw [map_sub, he X hx, show T (L X) = 0 from hk, sub_zero]

theorem pure_orbit_le :
    Filtered.rank (parabolicSpace a B) (lieSpace (rational_pointGroup w a B hB)) ≤ J.orbitRank := by
  have he := (J.filtered_strict h hB ht).rank_sub_image
  rw [h.map_lieSpace_torusHull J.torus_ne hB ht] at he
  exact sub_nonneg.mp (he.symm ▸ Filtered.rank_nonneg _ _)

end ZilberPink.Coordinates.JointFrame
