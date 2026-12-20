import ZilberPink.HodgeResidueCyclic

/-! Splitting a quasi-unipotent matrix into its cyclic and unipotent factors. -/

namespace ZilberPink.Coordinates.HodgeMinors.Residue

open Matrix NormedSpace
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {d : ℕ}

structure Data (T : Mat d) where
  m : ℕ
  pos : 0 < m
  N : Mat d
  nilp : IsNilpotent N
  pow_exp : exp N = T^m
  commute : Commute T N

theorem exists_data {T : Mat d} {m : ℕ} (hm : 0 < m) (hn : IsNilpotent (T^m-1)) :
    ∃ D : Data T, D.m = m := by
  obtain ⟨N,hN,he,hc,_⟩ := exists_nilpotent_log hn
  exact ⟨⟨m,hm,N,hN,by simpa using he,hc _ (((Commute.refl T).pow_right m).sub_right (Commute.one_right _))⟩,rfl⟩

theorem phase_multiple (A : Mat d) (n : ℕ) (z : ℂ) : phase A (n*z) = phase A z ^ n := by
  induction n with
  | zero => simp [phase]
  | succ n ih => rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,phase_add,ih,pow_succ]

theorem phase_smul (A : Mat d) (z c : ℂ) : phase (c • A) z = phase A (z*c) := by
  simp only [phase,smul_smul]

namespace Data

variable {T : Mat d} (D : Data T)

def S : Mat d := T * phase D.N (-(D.m:ℂ)⁻¹)
def eigen (j : Fin D.m) : ℂ := turn / D.m * (j.val:ℂ)
def part : Mat d := ∑ j : Fin D.m, D.eigen j • projection D.S j
def L : Mat d := D.part + (D.m:ℂ)⁻¹ • D.N
def P (t : ℂ) : Mat d := ∑ j : Fin D.m, t^j.val • projection D.S j

theorem m_ne : (D.m:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr D.pos.ne'

theorem S_pow : D.S^D.m = 1 := by
  have hc : Commute T (phase D.N (-(D.m:ℂ)⁻¹)) := (D.commute.smul_right _).exp_right
  rw [S,hc.mul_pow,← phase_multiple,mul_neg,mul_inv_cancel₀ D.m_ne,← D.pow_exp,
    show exp D.N = phase D.N 1 by simp [phase],← phase_add,add_neg_cancel,phase,zero_smul,exp_zero]

theorem commute_S : Commute D.N D.S :=
  D.commute.symm.mul_right (((Commute.refl D.N).smul_right _).exp_right)

theorem commute_part {A : Mat d} (h : Commute A D.S) : Commute A D.part := by
  change A * D.part = D.part * A
  unfold part
  rw [Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => ((commute_projection h j).smul_right _).eq

theorem part_mul (i : Fin D.m) : D.part * projection D.S i = D.eigen i • projection D.S i := by
  unfold part
  rw [Finset.sum_mul,Finset.sum_eq_single i]
  · rw [smul_mul_assoc,projection_square D.pos D.S_pow]
  · intro j _ hj
    rw [smul_mul_assoc,projection_cross D.pos D.S_pow hj,smul_zero]
  simp

theorem commute_L (i : Fin D.m) : Commute D.L (projection D.S i) :=
  (D.commute_part (commute_projection (Commute.refl D.S) i).symm).symm.add_left
    ((commute_projection D.commute_S i).smul_left _)

end Data
end
end ZilberPink.Coordinates.HodgeMinors.Residue
