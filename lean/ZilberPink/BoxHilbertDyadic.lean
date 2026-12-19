import ZilberPink.BoxHilbertScale
import ZilberPink.FineSample

/-!
# Fitting a box with controlled height into a given polydisk
-/

namespace ZilberPink.BoxHilbert

open Polynomial
noncomputable section

open Coordinates Precision Separation
variable {n : ℕ} {E : CoeffField} [NumberField E]

theorem exists_box (he : Gaussian.field ≤ E) (y : Vec n) (m : ℕ) {R : ℝ}
    (hR : 2/(2:ℝ)^m < R) (hy : ∀ i, ‖y i‖ + 1 ≤ (2:ℝ)^m) :
    ∃ B : Box E n, (∀ i, HeightLE (B.center i) (3*(m+2)+1)) ∧ HeightLE B.scalar (2*(m+2)) ∧
      Set.MapsTo B.stretch (Metric.ball 0 3) (Metric.ball y R) := by
  let k := m+2
  have hK : (2:ℝ)^k = 2^m * 4 := by rw [show k = m+2 from rfl,pow_add]; norm_num
  have hp : 0 < (2:ℝ)^k := by positivity
  have h (i) : Clear E (2^k) (k+1) (Gaussian.approx k (y i)) :=
    (Gaussian.approx_clear k _ ((hy i).trans (by rw [hK]; linarith [show (0:ℝ)<2^m by positivity]))).of_le he
  have h' := h
  choose c hc _ using h'
  let r := ((2:E)^k)⁻¹
  let B : Box E n := ⟨c,r,inv_ne_zero (pow_ne_zero _ (by norm_num))⟩
  have h₁ (i) : HeightLE (c i) (3*k+1) := by
    have ht : Clear E (2^k) (k+1) (c i:ℂ) := (hc i).symm ▸ h i
    exact (ht.height (by positivity) le_rfl).mono (by omega)
  have h₂ : HeightLE r (2*k) := by
    rw [show r = ((2:E)^k)⁻¹ from rfl,HeightLE,Height.logHeight₁_inv,show 2*k = k*2 from Nat.mul_comm _ _]
    exact (HeightLE.natCast (K:=E) 2).pow k
  have hr : ‖(r:ℂ)‖ = ((2:ℝ)^k)⁻¹ := by
    change ‖(algebraMap E ℂ) ((2^k)⁻¹)‖ = _
    simp only [map_inv₀,map_pow,map_ofNat,norm_inv,norm_pow]
    norm_num
  refine ⟨B,h₁,h₂,fun z hz => ?_⟩
  rw [Metric.mem_ball,dist_zero_right] at hz
  rw [Metric.mem_ball,dist_eq_norm]
  refine lt_of_le_of_lt ?_ hR
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  change ‖(c i:ℂ)+(r:ℂ)*z i-y i‖ ≤ _
  have ht : ‖(c i:ℂ)-y i‖ ≤ 2/(2:ℝ)^k := by
    rw [show (c i:ℂ) = Gaussian.approx k (y i) from hc i,norm_sub_rev]
    exact Gaussian.approx_error _ _
  have hh : ‖(r:ℂ)*z i‖ ≤ 3/(2:ℝ)^k := by
    rw [norm_mul,hr,div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm z i).trans hz.le) (inv_nonneg.mpr hp.le)
  rw [add_sub_right_comm]
  refine (norm_add_le _ _).trans ((add_le_add ht hh).trans ?_)
  rw [← add_div,hK,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [show (0:ℝ)<2^m by positivity]

end
end ZilberPink.BoxHilbert
