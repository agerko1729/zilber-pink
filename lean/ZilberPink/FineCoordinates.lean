import ZilberPink.AAPCoordinates
import ZilberPink.AAVNormalize

/-!
# Independent coordinates with a bounded tangent lift

Maximizing a coordinate minor bounds the entries of
the lift by one, independently of the equations.
-/

namespace ZilberPink.Precision.Locus

open Filter Metric Coordinates Separation MvPolynomial
open scoped Topology
noncomputable section

variable {n : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {x : ℕ → Vec n}
    (N : MaximalSystem L u x)

namespace MaximalSystem

structure TangentLift (a : ℕ) (j : Fin (dimension N.s) ↪ Fin n) where
  D : Vec (dimension N.s) →L[ℂ] Vec n
  bound : ‖D‖ ≤ dimension N.s
  projection : ∀ v, selectMap j (D v) = v
  tangent : ∀ v, D v ∈ N.tangentSpace a
  inverse : ∀ v ∈ N.tangentSpace a, D (selectMap j v) = v

theorem exists_tangentLift (a : ℕ) :
    ∃ j : Fin (dimension N.s) ↪ Fin n, Nonempty (N.TangentLift a j) := by
  let C := N.chart a
  let H := fderiv ℂ C.c 0
  let A := LinearMap.toMatrix' H.toLinearMap
  have he (v) : A.mulVec v = H v := LinearMap.toMatrix'_mulVec _ _
  have hi : LinearIndependent ℂ A.col := by
    apply Matrix.mulVec_injective_iff.mp
    intro u v h
    exact C.immersed ((he u).symm.trans (h.trans (he v)))
  obtain ⟨i,hd,hb⟩ := exists_bounded_columns A hi
  let B := A.submatrix i id
  let D := (A * B⁻¹).mulVecLin.toContinuousLinearMap
  have hD (v) : D v = H (B⁻¹.mulVec v) := (Matrix.mulVec_mulVec v A B⁻¹).symm.trans (he _)
  have hP (v) : selectMap i (H v) = B.mulVec v := by rw [← he]; rfl
  have hu := isUnit_iff_ne_zero.mpr hd
  have hp (v) : selectMap i (D v) = v := by
    rw [hD,hP,Matrix.mulVec_mulVec,B.mul_nonsing_inv hu,Matrix.one_mulVec]
  have hinj : Function.Injective i := by
    intro j k hjk
    by_contra hn
    have h : selectMap i (D (Pi.single j 1)) j = selectMap i (D (Pi.single j 1)) k := congrArg (D (Pi.single j 1)) hjk
    simp [hp,Ne.symm hn] at h
  refine ⟨⟨i,hinj⟩,⟨D,?_,hp,fun v => (C.tangent _).mp ⟨_,(hD v).symm⟩,?_⟩⟩
  · apply D.opNorm_le_bound (Nat.cast_nonneg _)
    intro v
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro j
    change ‖∑ k, (A * B⁻¹) j k * v k‖ ≤ _
    calc
      _ ≤ ∑ k, ‖(A * B⁻¹) j k * v k‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin (dimension N.s), ‖v‖ := by
        apply Finset.sum_le_sum
        intro k _
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hb _ _)).trans (norm_le_pi_norm _ _)
      _ = _ := by simp
  intro v hv
  obtain ⟨w,rfl⟩ := (C.tangent _).mpr hv
  change D (selectMap i (H w)) = H w
  rw [hD,hP,Matrix.mulVec_mulVec,B.nonsing_inv_mul hu,Matrix.one_mulVec]

end MaximalSystem
end
end ZilberPink.Precision.Locus
