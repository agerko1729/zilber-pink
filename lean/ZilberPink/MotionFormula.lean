import ZilberPink.MotionField

/-!
# Differential of the interpolated velocity field
-/

namespace ZilberPink.Energy.Motion

open Function Set Filter
open scoped Topology
noncomputable section

variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] (p : ι ↪ ℂ)

variable (u : ι → ℂ)

theorem fit_differential (i : ι) (x v : ℂ) :
    fderiv ℝ (fit p u i) x v = slope p u x * v + (x-p i)*fderiv ℝ (slope p u) x v := by
  have hf := ((smooth_interpolate p (secant p u)).differentiable one_ne_zero x).hasFDerivAt
  have hd := (hf.fun_mul ((hasFDerivAt_id x).sub_const (p i))).const_add (u i)
  exact DFunLike.congr_fun hd.fderiv v

def errorTerm (x v : ℂ) (j i : ι) : ℂ :=
  weight p i x • ((x-p i)*fderiv ℝ (slope p u) x v) +
  fderiv ℝ (weight p i) x v • (fit p u i x-fit p u j x)

theorem differential (j : ι) (x v : ℂ) :
    fderiv ℝ (field p u) x v - slope p u x*v = ∑ i, errorTerm p u x v j i := by
  let b := fit p u j x
  have he : field p u = fun z => (∑ i, weight p i z • (fit p u i z-b)) + b := by
    funext z
    simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,sum_weight,one_smul,sub_add_cancel,field]
  have h (i) := ((smooth_weight p i).differentiable one_ne_zero x).hasFDerivAt.smul
    (((smooth_fit p u i).differentiable one_ne_zero x).hasFDerivAt.sub_const b)
  have hd := ((HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => h i).add_const b).fderiv
  rw [he]
  change fderiv ℝ (fun z => (∑ i, ((weight p i) • (fun y => fit p u i y-b)) z) + b) x v - _ = _
  rw [hd,sub_eq_iff_eq_add]
  conv_rhs => rhs; rw [← one_smul ℝ (slope p u x*v),← sum_weight p x,Finset.sum_smul]
  rw [← Finset.sum_add_distrib]
  rw [ContinuousLinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change weight p i x • fderiv ℝ (fit p u i) x v + (fderiv ℝ (weight p i) x v) • (fit p u i x-b) = _
  rw [fit_differential,smul_add]
  unfold errorTerm b
  abel

end
end ZilberPink.Energy.Motion
