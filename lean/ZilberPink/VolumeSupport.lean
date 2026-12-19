import ZilberPink.VolumeStieltjes
import ZilberPink.RectangleResidual

/-!
# Bounded support of the relative law from shifted joins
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
