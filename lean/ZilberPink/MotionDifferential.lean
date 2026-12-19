import Mathlib.Topology.Algebra.Module.Cardinality
import ZilberPink.MotionFormula

/-!
# A bound on the nonconformal part of the derivative throughout the plane
-/

namespace ZilberPink.Energy.Motion

open Function Set Filter
open scoped Topology
noncomputable section

variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] (p : ι ↪ ℂ)

variable (u : ι → ℂ)

def limitCost (ι : Type*) [Fintype ι] [DecidableEq ι] : ℝ := Fintype.card ι * (12+8*cost ι)

variable (hs : Consistent p (secant p u)) {x v : ℂ} (hv : ‖v‖ ≤ 1)
include hs hv

theorem norm_error (hx : x ∉ range p) (j i : ι) (he : sq p j x ≤ sq p i x) :
    ‖errorTerm p u x v j i‖ ≤ 12+8*cost ι := by
  unfold errorTerm
  refine (norm_add_le _ _).trans (add_le_add ?_ (derivative_fit_error p u hs hx i j he v hv))
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (weight_nonneg ..),norm_mul,← mul_assoc]
  exact (mul_le_mul (weight_dist p i hx) (derivative_interpolate p _ hx v hv)
    (norm_nonneg _) (radius_pos p hx).le).trans_eq (mul_div_cancel₀ _ (radius_pos p hx).ne')

theorem norm_distortion_off (hx : x ∉ range p) :
    ‖fderiv ℝ (field p u) x v - slope p u x*v‖ ≤ limitCost ι := by
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ (fun i => sq p i x) Finset.univ_nonempty
  rw [differential p u j]
  calc
    _ ≤ ∑ i, ‖errorTerm p u x v j i‖ := norm_sum_le _ _
    _ ≤ ∑ _ : ι, (12+8*cost ι) := Finset.sum_le_sum fun i hi => norm_error p u hs hv hx j i (hj i hi)
    _ = _ := by simp only [limitCost,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

theorem norm_distortion (x : ℂ) :
    ‖fderiv ℝ (field p u) x v - slope p u x*v‖ ≤ limitCost ι := by
  have hf := (smooth_field p u).continuous_fderiv (by simp)
  have hc : Continuous (fun z => ‖fderiv ℝ (field p u) z v - slope p u z*v‖) :=
    ((hf.clm_apply continuous_const).sub ((smooth_interpolate p _).continuous.mul continuous_const)).norm
  exact closure_minimal (fun _ h => norm_distortion_off p u hs hv h) (isClosed_le hc continuous_const)
    ((finite_range p).countable.dense_compl ℂ x)

end
end ZilberPink.Energy.Motion
