import ZilberPink.ACHBranch
import ZilberPink.CycloFourier

/-! Fourier projections for a complex matrix of finite order. -/

namespace ZilberPink.Coordinates.HodgeMinors.Residue

open Matrix
noncomputable section

variable {d m : ℕ}

def root (m : ℕ) : ℂ := Complex.exp (turn / m)

theorem primitive (hm : 0 < m) : IsPrimitiveRoot (root m) m :=
  Complex.isPrimitiveRoot_exp _ hm.ne'

def projection (S : Mat d) (i : Fin m) : Mat d :=
  (m:ℂ)⁻¹ • ∑ k ∈ Finset.range m, ((root m ^ (i:ℕ))⁻¹ • S)^k

theorem commute_projection {A S : Mat d} (h : Commute A S) (i : Fin m) : Commute A (projection S i) := by
  unfold projection
  apply Commute.smul_right
  change A * _ = _ * A
  rw [Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => ((h.smul_right _).pow_right j).eq

theorem mul_projection {S : Mat d} (hm : 0 < m) (hs : S^m = 1) (i : Fin m) :
    S * projection S i = root m ^ (i:ℕ) • projection S i := by
  let c := root m ^ (i:ℕ)
  have hc : c^m = 1 := by unfold c; rw [pow_right_comm,(primitive hm).pow_eq_one,one_pow]
  have hn : c ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
  let A := c⁻¹ • S
  have he : A^m = 1 := by simp [A,smul_pow,inv_pow,hc,hs]
  have hh := geom_sum_mul A m
  rw [he,sub_self,mul_sub,mul_one,sub_eq_zero] at hh
  have hp : projection S i * A = projection S i := by
    change ((m:ℂ)⁻¹ • ∑ k ∈ Finset.range m, A^k) * A = _
    rw [smul_mul_assoc,hh]
    rfl
  rw [(commute_projection (Commute.refl S) i).eq]
  change _ = c • projection S i
  calc
    _ = c • (projection S i * A) := by unfold A; rw [mul_smul_comm,smul_smul,mul_inv_cancel₀ hn,one_smul]
    _ = _ := by rw [hp]

theorem sum_projection (S : Mat d) (hm : 0 < m) : ∑ i : Fin m, projection S i = 1 := by
  have hz (k : ℕ) (hk : k < m) (hn : k ≠ 0) :
      ∑ i : Fin m, ((root m ^ (i : ℕ))⁻¹ • S)^k = 0 := by
    have he (i : Fin m) : ((root m ^ (i : ℕ))⁻¹ • S)^k = ((root m^k)⁻¹)^(i:ℕ) • S^k := by
      rw [smul_pow,inv_pow,inv_pow,pow_right_comm]
    simp_rw [he]
    rw [← Finset.sum_smul,CycloSpecialization.sum_pow_zero,zero_smul]
    · rw [inv_pow,pow_right_comm,(primitive hm).pow_eq_one,one_pow,inv_one]
    intro h
    exact hn ((primitive hm).pow_inj hk hm ((inv_eq_one.mp h).trans (pow_zero _).symm))
  simp only [projection,← Finset.smul_sum,Finset.sum_comm (s := Finset.univ) (t := Finset.range m)]
  rw [Finset.sum_eq_single 0 (fun b hb hn => hz b (Finset.mem_range.mp hb) hn)
    (fun h => (h (Finset.mem_range.mpr hm)).elim)]
  simp only [pow_zero,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℂ,smul_smul,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hm.ne'),one_smul]

theorem projection_cross {S : Mat d} (hm : 0 < m) (hs : S^m = 1) {i j : Fin m} (h : i ≠ j) :
    projection S i * projection S j = 0 := by
  by_contra hn
  apply h
  apply Fin.ext
  apply (primitive hm).pow_inj i.isLt j.isLt
  apply smul_left_injective ℂ hn
  change _ • (projection S i * projection S j) = _ • (projection S i * projection S j)
  rw [← smul_mul_assoc,← mul_projection hm hs,(commute_projection (Commute.refl S) i).eq,
    mul_assoc,mul_projection hm hs,mul_smul_comm]

theorem projection_square {S : Mat d} (hm : 0 < m) (hs : S^m = 1) (i : Fin m) :
    projection S i * projection S i = projection S i := by
  calc
    _ = ∑ j : Fin m, projection S j * projection S i :=
      (Finset.sum_eq_single i (fun j _ h => projection_cross hm hs h) (by simp)).symm
    _ = _ := by rw [← Finset.sum_mul,sum_projection S hm,one_mul]

end
end ZilberPink.Coordinates.HodgeMinors.Residue
