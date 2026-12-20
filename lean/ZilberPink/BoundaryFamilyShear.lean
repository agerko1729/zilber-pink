import ZilberPink.BoundaryFamilyOrbit

/-! Clearing the fractional powers of the normalized residue on
one cyclic cover. The cleared matrix vanishes at the origin. -/

namespace ZilberPink.Fuchsian.BoundaryFamily

open Matrix Filter Set Coordinates HodgeMinors Residue
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {r m : ℕ} {T : Mat r} (D : Residue.Data T)

def erase (L : Fin m → Mat r) (z : ℂ) := ∑ i : Fin m, z^(m-i.val) • L i

def pieces := fun i : Fin D.m => projection D.S i

theorem erase_zero (L : Fin m → Mat r) : erase L 0 = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  rw [zero_pow (Nat.sub_ne_zero_of_lt i.isLt),zero_smul]

theorem analytic_erase (L : Fin m → Mat r) (t : ℂ) : AnalyticAt ℂ (erase L) t :=
  Finset.analyticAt_fun_sum _ fun _ _ => (analyticAt_id.pow _).smul analyticAt_const

theorem analytic_P (t : ℂ) : AnalyticAt ℂ D.P t :=
  Finset.analyticAt_fun_sum _ fun _ _ => (analyticAt_id.pow _).smul analyticAt_const

theorem P_piece (t : ℂ) (j : Fin D.m) : D.P t * pieces D j = t^j.val • pieces D j := by
  rw [Residue.Data.P,Finset.sum_mul,Finset.sum_eq_single j]
  · rw [smul_mul_assoc,pieces,projection_square D.pos D.S_pow]
  · intro i _ hi
    rw [smul_mul_assoc,pieces,projection_cross D.pos D.S_pow hi,smul_zero]
  simp

theorem P_mul (z t : ℂ) : D.P (z*t) = D.P z * D.P t := by
  conv_rhs => rhs; rw [Residue.Data.P]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (z*t)^i.val • pieces D i = D.P z * (t^i.val • pieces D i)
  rw [mul_smul_comm,P_piece,smul_smul,mul_pow,mul_comm]

theorem P_commute (z : ℂ) : Commute D.N (D.P z) := by
  unfold Commute SemiconjBy Residue.Data.P
  rw [Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => ((commute_projection D.commute_S i).smul_right _).eq

theorem P_erase (t : ℂ) : D.P t * erase (pieces D) t = t^D.m • (1:Mat r) := by
  rw [erase,Finset.mul_sum,←sum_projection D.S D.pos,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_smul_comm,P_piece,smul_smul,←pow_add,Nat.sub_add_cancel i.isLt.le]
  rfl

theorem erase_eq {t : ℂ} (ht : t ≠ 0) : erase (pieces D) t = t^D.m • (D.P t)⁻¹ := by
  have h := congrArg ((D.P t)⁻¹ * ·) (P_erase D t)
  dsimp only at h
  rwa [nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr (D.P_det ht)),mul_smul_comm,mul_one] at h

theorem intertwines_erase {U : Mat r} {L : Fin m → Mat r} {K : Fin m → Mat r}
    (he : ∀ i, U * L i = K i * U) (t : ℂ) : U * erase L t = erase K t * U := by
  simp only [erase,Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc,he]

end
end ZilberPink.Fuchsian.BoundaryFamily
