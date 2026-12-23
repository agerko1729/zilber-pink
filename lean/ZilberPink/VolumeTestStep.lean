import ZilberPink.VolumeStieltjes
import ZilberPink.RectangleResidual
import ZilberPink.RelativePositiveDrop

/-!
# Matching the finite differences of the Stieltjes law and the volume gain
-/

/-!
## Bounded support of the relative law from shifted joins
-/

namespace ZilberPink.Transport

open Function Set Filter
open scoped Topology
noncomputable section

namespace Volume

variable {X : Type*} [Lattice X] (V : Volume X)

open MeasureTheory
variable (a b : X)

theorem ae_le {s : ℝ} (h : b ≤ V.sh s a) : ∀ᵐ x ∂V.measure a b, x ≤ s := by
  rw [ae_iff]
  simp only [not_le]
  change V.measure a b (Ioi s) = 0
  rw [V.measure_upper,V.tail_high a b h,ENNReal.ofReal_zero]

theorem ae_gt {s : ℝ} (h : a ≤ V.sh (-(s+1)) b) : ∀ᵐ x ∂V.measure a b, s < x := by
  rw [ae_iff]
  simp only [not_lt]
  change (V.cdf a b).measure (Iic s) = 0
  rw [StieltjesFunction.measure_Iic _ (V.cdf_bot a b)]
  change ENNReal.ofReal (1-V.tail a b s-0) = 0
  simp [V.tail_low a b h]

theorem ae_bounded : ∃ R, ∀ᵐ x ∂V.measure a b, |x| ≤ R := by
  obtain ⟨u,hu⟩ := V.cover b a
  obtain ⟨v,hv⟩ := V.cover a b
  refine ⟨max u (v+1),?_⟩
  have h' := V.ae_gt a b (s := -v-1) (by simpa using hv)
  filter_upwards [V.ae_le a b hu,h'] with x hx hy
  exact abs_le.mpr ⟨by linarith only [hy,le_max_right u (v+1)], hx.trans (le_max_left _ _)⟩

def law : Law where
  μ := V.measure a b
  prob := inferInstance
  sq_integrable := by
    obtain ⟨R,hR⟩ := V.ae_bounded a b
    refine (integrable_const (R^2)).mono' (by fun_prop) ?_
    filter_upwards [hR] with x hx
    rw [Real.norm_eq_abs,abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hx 2

end Volume

end
end ZilberPink.Transport

/-! ## Agreement on the grid -/

namespace ZilberPink.Transport

open Function Set Filter
open scoped Topology
noncomputable section

namespace Volume

variable {X : Type*} [Lattice X] (V : Volume X)

open MeasureTheory
variable (a b : X)

def error (x : ℝ) := (V.law a b).test false x - V.F a b x

theorem law_upper (x : ℝ) : (V.law a b).μ.real (Ioi x) = V.tail a b x := by
  change (V.measure a b (Ioi x)).toReal = _
  rw [V.measure_upper,ENNReal.toReal_ofReal (V.tail_range a b x).1]

theorem error_step (x : ℝ) (n : ℕ) :
    |V.error a b x - V.error a b (x+step n)| ≤ (V.tail a b x - V.tail a b (x+step n)) * step n := by
  have hs := (step_pos n).le
  have he := (V.law a b).test_drop (le_add_of_nonneg_right (a := x) hs)
  rw [V.law_upper,V.law_upper,add_sub_cancel_left] at he
  have hp := mul_le_mul_of_nonneg_right (V.le_tail a b x n) hs
  have hq := mul_le_mul_of_nonneg_right (V.tail_next a b x n) hs
  rw [V.slopeTail_mul] at hp hq
  unfold error
  rw [abs_le]
  constructor <;> linarith only [he.1,he.2,hp,hq]

theorem error_grid (x : ℝ) (n m : ℕ) :
    |V.error a b x - V.error a b (x+m*step n)| ≤ (V.tail a b x - V.tail a b (x+m*step n)) * step n := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]
    exact (abs_sub_le _ (V.error a b (x+m*step n)) _).trans
      ((add_le_add ih (V.error_step a b _ n)).trans_eq (by ring))

theorem error_zero {s : ℝ} (h : b ≤ V.sh s a) : V.error a b s = 0 := by
  rw [error,V.F_zero h,sub_zero]
  apply integral_eq_zero_of_ae
  exact (V.ae_le a b h).mono fun _ hx => max_eq_right (sub_nonpos.mpr hx)

end Volume

end
end ZilberPink.Transport
