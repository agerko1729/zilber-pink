import ZilberPink.Energy.Mass
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Chain rule for the reciprocal energy and the bounded potential
-/

namespace ZilberPink.Energy.Weak

open Set Filter Function InnerProductSpace

noncomputable section

def reciprocal (y : ℝ) : ℝ := -1/y
def potential (y : ℝ) : ℝ := y/(1+y)
def multiplier (y : ℝ) : ℝ := potential y ^ 2

def density (e : ℂ → ℝ) (x : ℂ) : ℝ := flux (e x) * ‖fderiv ℝ (Real.log ∘ e) x‖^2

theorem hasDerivAt_reciprocal {y : ℝ} (hy : 0 < y) : HasDerivAt reciprocal (1/y^2) y := by
  simpa only [reciprocal,zero_mul,mul_one,zero_sub,neg_neg] using
    (hasDerivAt_const y (-1:ℝ)).fun_div (hasDerivAt_id' y) hy.ne'

theorem hasDerivAt_potential {y : ℝ} (hy : 0 < y) : HasDerivAt potential (1/(1+y)^2) y := by
  simpa only [potential,one_mul,mul_one,add_sub_cancel_right] using
    (hasDerivAt_id' y).fun_div ((hasDerivAt_id' y).const_add 1) (by positivity)

theorem hasDerivAt_multiplier {y : ℝ} (hy : 0 < y) : HasDerivAt multiplier (flux y) y := by
  have hd := (hasDerivAt_potential hy).fun_pow 2
  have he : (2:ℝ)*potential y*(1/(1+y)^2) = flux y := by
    unfold potential flux
    field_simp
  simpa only [multiplier,Nat.cast_ofNat,Nat.reduceSub,pow_one,he] using hd

theorem smooth_multiplier {y : ℝ} (hy : 0 < y) : ContDiffAt ℝ 1 multiplier y :=
  (contDiffAt_id.div (contDiffAt_const.add contDiffAt_id) (by positivity : 1+y ≠ 0)).pow 2

variable {x : ℂ} {e : ℂ → ℝ}

theorem gradient_norm (e : ℂ → ℝ) (x : ℂ) : ‖gradient e x‖ = ‖fderiv ℝ e x‖ :=
  (toDual ℝ ℂ).symm.norm_map _

theorem gradient_comp {f : ℝ → ℝ} {a : ℝ} (he : DifferentiableAt ℝ e x) (hf : HasDerivAt f a (e x)) :
    gradient (f ∘ e) x = a • gradient e x := by
  rw [gradient,(hf.comp_hasFDerivAt x he.hasFDerivAt).fderiv,map_smul,gradient]

theorem potential_gradient (he : DifferentiableAt ℝ e x) (hp : 0 < e x) :
    gradient (potential ∘ e) x = (e x / (1+e x)^2) • gradient (Real.log ∘ e) x := by
  rw [gradient_comp he (hasDerivAt_potential hp),gradient_comp he (Real.hasDerivAt_log hp.ne'),smul_smul]
  congr 1
  field_simp

theorem gradient_identities (he : DifferentiableAt ℝ e x) (hp : 0 < e x) :
    gradient (potential ∘ e) x = multiplier (e x) • gradient (reciprocal ∘ e) x ∧
      fderiv ℝ (multiplier ∘ e) x (gradient (reciprocal ∘ e) x) = density e x ∧
        0 ≤ density e x := by
  rw [gradient_comp he (hasDerivAt_potential hp),gradient_comp he (hasDerivAt_reciprocal hp)]
  refine ⟨?_,?_,by unfold density flux; positivity⟩
  · rw [smul_smul]
    congr 1
    unfold multiplier potential
    field_simp
  · have hd := ((hasDerivAt_multiplier hp).comp_hasFDerivAt x he.hasFDerivAt).fderiv
    have hl := ((Real.hasDerivAt_log hp.ne').comp_hasFDerivAt x he.hasFDerivAt).fderiv
    rw [density,hd,hl,ContinuousLinearMap.smul_apply,map_smul,smul_eq_mul,smul_eq_mul,
      ← inner_gradient_left he,real_inner_self_eq_norm_sq,gradient_norm,norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hp.le)]
    ring

end
end ZilberPink.Energy.Weak
