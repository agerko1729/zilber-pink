import ZilberPink.CycloFourier

/-!
# Sparsity by centering the integral coordinates

Discard the constant Fourier mode. An integer
different from the closest integer to the mean
contributes at least one quarter to the variance.
-/

namespace ZilberPink.CycloSpecialization

open Polynomial
noncomputable section
open scoped NumberField

variable {p : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) (hp : 0 < p)
include hζ hp

theorem spectrum_shift (a : Fin p → ℝ) (m : ℝ) (i : Fin p) (hi : (i:ℕ) ≠ 0) :
    spectrum ζ (fun j => a j - m) i = spectrum ζ a i := by
  have he : (ζ^(i:ℕ))^p = 1 := by rw [pow_right_comm,hζ.pow_eq_one,one_pow]
  have hn : ζ^(i:ℕ) ≠ 1 := by
    intro hh
    exact hi (hζ.pow_inj i.isLt hp (hh.trans (pow_zero _).symm))
  have hv : ∑ j : Fin p, (ζ^(j:ℕ))^(i:ℕ) = 0 := by
    simpa only [pow_right_comm ζ (i:ℕ)] using sum_pow_zero he hn
  simp only [spectrum,Complex.ofReal_sub,sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum,hv,
    mul_zero,sub_zero]

theorem variance (a : Fin p → ℤ) {M : ℝ}
    (ha : ∀ i : Fin p, (i:ℕ) ≠ 0 → ‖spectrum ζ (fun j => a j) i‖ ≤ M) :
    ∃ c : ℤ, ((Finset.univ.filter (fun j => a j ≠ c)).card:ℝ) ≤ 4*M^2 := by
  classical
  let m : ℝ := (∑ j, (a j:ℝ))/p
  let b := fun j => (a j:ℝ)-m
  have hp' : (0:ℝ) < p := Nat.cast_pos.mpr hp
  have hs : ∑ j, b j = 0 := by
    simp only [b,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,m,
      mul_div_cancel₀ _ hp'.ne',sub_self]
  have hi (i : Fin p) : ‖spectrum ζ b i‖^2 ≤ M^2 := by
    rcases eq_or_ne (i:ℕ) 0 with h|h
    · simp [spectrum,h,← Complex.ofReal_sum,hs,sq_nonneg]
    rw [show spectrum ζ b i = _ from spectrum_shift hζ hp (fun j => a j) m i h]
    exact pow_le_pow_left₀ (norm_nonneg _) (ha i h) _
  have hsum : ∑ j, (b j)^2 ≤ M^2 := by
    apply (mul_le_mul_iff_right₀ hp').mp
    rw [← parseval hζ hp]
    simpa [nsmul_eq_mul] using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hi i)
  let c := round m
  let S := Finset.univ.filter (fun j => a j ≠ c)
  have hb (j : Fin p) (hj : j ∈ S) : 1/4 ≤ (b j)^2 := by
    have hd : 1 ≤ |(a j:ℝ)-c| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr (Finset.mem_filter.mp hj).2)
    have hh : |(a j:ℝ)-c| ≤ |b j|+|m-c| := abs_sub_le _ _ _
    have hc : |m-c| ≤ 1/2 := abs_sub_round m
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) (show 1/2 ≤ |b j| by linarith) 2
    rw [sq_abs] at h
    linarith
  have hh : (S.card:ℝ)*(1/4) ≤ ∑ j ∈ S, (b j)^2 := by
    simpa [nsmul_eq_mul] using Finset.sum_le_sum hb
  have he := hh.trans ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)).trans hsum)
  exact ⟨c,by linarith⟩

end
end ZilberPink.CycloSpecialization
