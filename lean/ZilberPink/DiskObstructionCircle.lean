import ZilberPink.CycloFourier
import ZilberPink.LineApproxSize

/-!
# Coefficients from a finite grid on the unit circle
-/

namespace ZilberPink.Precision.DiskObstruction

open Polynomial
noncomputable section

private theorem orthogonal {n : ℕ} {ζ : ℂ} (hn : 0 < n) (hζ : IsPrimitiveRoot ζ n) (j k : Fin n) :
    ∑ i : Fin n, (ζ^j.val / ζ^k.val)^i.val = if j = k then (n:ℂ) else 0 := by
  have hk := pow_ne_zero k.val (hζ.ne_zero hn.ne')
  split_ifs with h
  · subst j
    simp [hk]
  apply CycloSpecialization.sum_pow_zero
  · rw [div_pow,pow_right_comm ζ j.val,pow_right_comm ζ k.val,hζ.pow_eq_one,one_pow,one_pow,div_one]
  exact fun he => h (Fin.ext (hζ.pow_inj j.isLt k.isLt ((div_eq_one_iff_eq hk).mp he)))

private theorem fourier {n : ℕ} {ζ : ℂ} (hn : 0 < n) (hζ : IsPrimitiveRoot ζ n)
    {p : Polynomial ℂ} (hd : p.natDegree < n) (k : Fin n) :
    ∑ i : Fin n, p.eval (ζ^i.val)/(ζ^i.val)^k.val = p.coeff k.val * n := by
  have h (i : Fin n) : p.eval (ζ^i.val)/(ζ^i.val)^k.val =
      ∑ j : Fin n, p.coeff j.val * (ζ^j.val/ζ^k.val)^i.val := by
    rw [eval_eq_sum_range' hd,← Fin.sum_univ_eq_sum_range,Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [div_pow,mul_div_assoc,pow_right_comm ζ j.val,pow_right_comm ζ k.val]
  simp_rw [h]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum,orthogonal hn hζ]
  simp [mul_ite]

theorem coeff_circle {p : Polynomial ℂ} {A : ℝ} (h : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖p.eval z‖ ≤ A) (k : ℕ) :
    ‖p.coeff k‖ ≤ A := by
  let n := p.natDegree + k + 1
  have hn : 0 < n := by omega
  have hζ := Complex.isPrimitiveRoot_exp_of_coprime 1 n hn.ne' (by simp)
  obtain ⟨ζ,hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ n := ⟨_,hζ⟩
  have hu : ‖ζ‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hζ.pow_eq_one hn.ne'
  have he := fourier hn hζ (show p.natDegree < n by omega) ⟨k,by omega⟩
  apply (mul_le_mul_iff_left₀ (Nat.cast_pos.mpr hn : (0:ℝ)<n)).mp
  calc
    _ = ‖p.coeff k * (n:ℂ)‖ := by rw [norm_mul,Complex.norm_natCast]
    _ = ‖∑ i : Fin n, p.eval (ζ^i.val)/(ζ^i.val)^k‖ := congrArg norm he.symm
    _ ≤ ∑ i : Fin n, ‖p.eval (ζ^i.val)/(ζ^i.val)^k‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin n, A := by
      refine Finset.sum_le_sum fun i _ => ?_
      simp only [norm_div,norm_pow,hu,one_pow,div_one]
      exact h _ (by simp [norm_pow,hu])
    _ = A*n := by simp [mul_comm]

theorem coeff_disk {p : Polynomial ℂ} {R A : ℝ} (hR : 0 ≤ R) (h : ∀ z : ℂ, ‖z‖ ≤ R → ‖p.eval z‖ ≤ A)
    (i : ℕ) : ‖p.coeff i‖ * R^i ≤ A := by
  have hh := coeff_circle (p:=p.comp (C (R:ℂ)*X)) (A:=A) (fun z hz => by
    rw [eval_comp,eval_mul,eval_C,eval_X]
    apply h
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hR]
    exact mul_le_of_le_one_right hR hz) i
  simpa [comp_C_mul_X_coeff,norm_mul,norm_pow,abs_of_nonneg hR] using hh

end
end ZilberPink.Precision.DiskObstruction
