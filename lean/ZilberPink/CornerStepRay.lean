import ZilberPink.CornerStepChoose
import ZilberPink.CornerStepLimit
import ZilberPink.CornerStepScale

/-! # A sharp degree test on the determinant along a nilpotent ray -/

namespace ZilberPink.Coordinates.JointCusp.Corner

open Matrix Module WeightEstimate HodgeMinors Filter
open scoped Topology
noncomputable section

variable {r : ℕ} {w p : ℤ} {a : Fin r → ℤ} {N B : Mat r} (D : Chains N)
    (hr : ∀ σ : ℂ ≃+* ℂ, σ.mapMatrix N = N) (hn : IsNilpotent N)
    (P : Pick a p B) (Q : Pick a (w+1-p) B) {τ : Equiv.Perm (Fin r)} (hτ : ∀ i, a (τ i) = w-a i)
    {m : Fin r → ℤ} (hP : Filtered.AdaptedBasis P.c D.level m) (hQ : Filtered.AdaptedBasis Q.c D.level m)

include hτ hP hQ in
theorem normalized_eq (h : D.LimitFiltration w a B) (n : ℕ) :
    ‖(normalized D hr P Q τ m n).det‖ * ‖(mixed P Q τ B).det‖ =
      ‖(StepFrame.matrix a τ p (phase N (vertical n)*B)).det‖ / (radius n)^(exponent D w a p B) := by
  obtain ⟨_,_,hs,_⟩ := h.split
  rw [normalized,det_mul,det_mul,norm_mul,norm_mul,dilation_det D hr hs,one_mul,
    diagonal_power _ (radius_pos n),Finset.sum_neg_distrib,chosen_sum P Q τ hτ D hP hQ,
    _root_.zpow_neg,div_eq_mul_inv,mul_right_comm,← norm_mul,← det_mul,columns_mixed P Q τ hτ]

include hr hn hτ in
theorem ray_bound {b : Basis (Fin r) ℂ (Vec r)} (h : D.LimitFiltration w a B)
    (hb : Filtered.AdaptedBasis b D.level m) (p : ℤ) :
    ∃ C : ℝ, ∀ᶠ n in atTop, ‖(StepFrame.matrix a τ p (phase N (vertical n)*B)).det‖^2 ≤ C*height n^(exponent D w a p B) := by
  obtain ⟨P,hP⟩ := pick_on_ray h (hr (starRingAut (R := ℂ))) hb p
  obtain ⟨Q,hQ⟩ := pick_on_ray h (hr (starRingAut (R := ℂ))) hb (w+1-p)
  obtain ⟨M,hM⟩ := normalized_limit D hr hn P Q τ hP hQ
  have hc := (((continuous_id.matrix_det.tendsto M).comp hM).norm.mul_const ‖(mixed P Q τ B).det‖).pow 2
  let c := (‖M.det‖ * ‖(mixed P Q τ B).det‖)^2
  refine ⟨c+1,?_⟩
  filter_upwards [hc.eventually (eventually_le_nhds (lt_add_one c))] with n ht
  change (‖(normalized D hr P Q τ m n).det‖ * ‖(mixed P Q τ B).det‖)^2 ≤ _ at ht
  rw [normalized_eq D hr P Q hτ hP hQ h n,div_pow] at ht
  have he : (radius n^(exponent D w a p B))^2 = height n^(exponent D w a p B) := by rw [height,pow_two,pow_two,mul_zpow]
  rw [he] at ht
  exact (div_le_iff₀ (zpow_pos (pow_pos (radius_pos n) 2) _)).mp ht

end
end ZilberPink.Coordinates.JointCusp.Corner
