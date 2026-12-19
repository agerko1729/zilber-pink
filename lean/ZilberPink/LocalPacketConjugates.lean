import ZilberPink.LocalPacketTarget
import ZilberPink.LocalPacketProduct
import ZilberPink.KummerEffect

/-!
# Coefficient estimates in all conjugate polynomials

Apart from the constant shift, taking conjugates
of the coefficients can only replace the chosen
complex polynomial by its complex conjugate.
-/

namespace ZilberPink.Precision.LineApprox.LocalPacket

open Polynomial
noncomputable section
open scoped NumberField

variable {E : Type} [Field E] {J c : 𝓞 E} (hJ : J^2 = -1)
    (φ : 𝓞 E →+* ℂ) (hi : φ J = Complex.I)
include hJ hi

private theorem conjugate_part (σ : 𝓞 E →+* ℂ) (q r : Polynomial ℤ) (m k : ℕ) (i : ℕ) :
    let p := perturb m 0 k (gaussianPoly J q r)
    ‖(p.map σ).coeff i‖ = ‖(p.map φ).coeff i‖ := by
  let p := perturb m 0 k (gaussianPoly J q r)
  have eq (σ τ : 𝓞 E →+* ℂ) (h : σ J = τ J) : p.map σ = p.map τ := by
    simp only [p,perturb_map,gaussianPoly_map,h,map_zero]
  have he : (σ J)^2 = Complex.I^2 := by rw [← map_pow,hJ,map_neg,map_one,Complex.I_sq]
  change ‖(p.map σ).coeff i‖ = ‖(p.map φ).coeff i‖
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with he|he
  · rw [eq σ φ (he.trans hi.symm)]
  let τ := (starRingEnd ℂ).comp φ
  have ht : σ J = τ J := by simp [τ,hi,he]
  rw [eq σ τ ht,coeff_map,coeff_map]
  exact norm_star _

theorem conjugate_bound (σ : 𝓞 E →+* ℂ) (q r : Polynomial ℤ) (m k : ℕ) (i : ℕ) :
    let p := perturb m c k (gaussianPoly J q r)
    ‖(p.map σ).coeff i‖ ≤ ‖(p.map φ).coeff i‖ + ‖φ c‖ + ‖σ c‖ := by
  let p := perturb m c k (gaussianPoly J q r)
  let v := perturb m 0 k (gaussianPoly J q r)
  have he (τ : 𝓞 E →+* ℂ) : (p.map τ).coeff i = (v.map τ).coeff i + (C (τ c)).coeff i := by
    have h : p = v + C c := by unfold p v perturb; simp only [C_0]; abel
    rw [h,Polynomial.map_add,Polynomial.map_C,coeff_add]
  have hv (τ : 𝓞 E →+* ℂ) : ‖(C (τ c)).coeff i‖ ≤ ‖τ c‖ := by rw [coeff_C]; split <;> simp
  have h₁ := norm_add_le ((v.map σ).coeff i) ((C (σ c)).coeff i)
  have h₂ := norm_sub_le ((p.map φ).coeff i) ((C (φ c)).coeff i)
  rw [← he σ,conjugate_part hJ φ hi σ q r m k i] at h₁
  rw [← eq_sub_iff_add_eq.mpr (he φ).symm] at h₂
  change ‖(p.map σ).coeff i‖ ≤ ‖(p.map φ).coeff i‖ + ‖φ c‖ + ‖σ c‖
  linarith [hv σ,hv φ]

variable {m k : ℕ} {t : ℂ} {A : ℝ} (h : Majorant (m+2) t A)

include h in
theorem measures_perturb {q r : Polynomial ℤ} (hd : (gaussianPoly J q r).natDegree < m+2)
    (hv : ‖φ c‖ ≤ A) (hc : ∀ σ : E →+* ℂ, ‖coeffMap σ c‖ ≤ A)
    (hb : Bounds A 15 ((perturb (m+2) c k (gaussianPoly J q r)).map φ)) :
    Measures (perturb (m+2) c k (gaussianPoly J q r)) (A^17) := by
  intro σ
  let p := (perturb (m+2) c k (gaussianPoly J q r)).map (coeffMap σ)
  have hp : p.natDegree < m+2+1 := natDegree_map_le.trans_lt (by rw [perturb_degree hd]; omega)
  have hA : A ≤ A^15 := by simpa using pow_le_pow_right₀ h.one (by decide : 1 ≤ 15)
  have hB : 3*A^15 ≤ A^16 := by
    rw [pow_succ' A 15]
    exact mul_le_mul_of_nonneg_right (by linarith [h.large]) (pow_nonneg h.pos.le _)
  have hj (i : ℕ) : ‖p.coeff i‖ ≤ A^16 := by
    apply (conjugate_bound (c:=c) hJ φ hi (coeffMap σ) q r (m+2) k i).trans
    linarith [hc σ,hb i]
  calc
    _ ≤ p.sum (fun _ a => ‖a‖) := mahlerMeasure_le_sum_norm_coeff _
    _ = ∑ i ∈ Finset.range (m+2+1), ‖p.coeff i‖ := sum_over_range' _ (by simp) _ hp
    _ ≤ ∑ _ ∈ Finset.range (m+2+1), A^16 := Finset.sum_le_sum fun i _ => hj i
    _ ≤ _ := by
      rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add_one,pow_succ' A 16]
      exact mul_le_mul_of_nonneg_right h.degree (pow_nonneg h.pos.le _)

end
end ZilberPink.Precision.LineApprox.LocalPacket
