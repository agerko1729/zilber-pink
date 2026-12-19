import ZilberPink.YGFactors
import ZilberPink.DirichletCutoffs

/-!
# Dirichlet energy of products of smooth cutoffs
-/

namespace ZilberPink.Energy.Dirichlet

open Function Set Filter
open MeasureTheory
open scoped Topology ContDiff
noncomputable section

namespace LogCutoff

def rate (f : ℂ → ℝ) (z : ℂ) := ‖fderiv ℝ f z‖^2

structure Cost (f : ℂ → ℝ) (C : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  bounded : ∀ z, f z ∈ Icc 0 1
  integrable : Integrable (rate f)
  upper : (∫ z, rate f z) ≤ C

theorem of_bound {f v : ℂ → ℝ} {C : ℝ} (hs : ContDiff ℝ ∞ f)
    (hb : ∀ z, f z ∈ Icc 0 1) (hi : Integrable v) (hm : ∀ z, rate f z ≤ v z)
    (hu : (∫ z, v z) ≤ C) : Cost f C := by
  have hh : Integrable (rate f) := hi.mono' (((hs.continuous_fderiv (by simp)).norm.pow 2).aestronglyMeasurable)
    (.of_forall fun z => by rw [Real.norm_of_nonneg (show 0 ≤ rate f z from sq_nonneg _)]; exact hm z)
  exact ⟨hs,hb,hh,(integral_mono hh hi hm).trans hu⟩

variable {f g : ℂ → ℝ} {C D : ℝ}

theorem Cost.complement (h : Cost f C) : Cost (fun z => 1-f z) C := by
  refine of_bound (contDiff_const.sub h.smooth)
    (fun z => ⟨sub_nonneg.mpr (h.bounded z).2,sub_le_self _ (h.bounded z).1⟩) h.integrable ?_ h.upper
  intro z
  rw [rate,rate,((h.smooth.differentiable (by simp) z).hasFDerivAt.const_sub 1).fderiv,norm_neg]

theorem Cost.translate (h : Cost f C) (p : ℂ) : Cost (fun z => f (z-p)) C := by
  refine of_bound (h.smooth.comp (contDiff_id.sub contDiff_const)) (fun _ => h.bounded _)
    (h.integrable.comp_add_right (-p)) ?_ ?_
  · intro z
    rw [rate,rate,fderiv_comp_sub,← sub_eq_add_neg]
  rw [integral_add_right_eq_self]
  exact h.upper

theorem Cost.mul (hf : Cost f C) (hg : Cost g D) :
    Cost (fun z => f z*g z) (2*(C+D)) := by
  let h := fun z => f z*g z
  have hc : ContDiff ℝ ∞ h := hf.smooth.mul hg.smooth
  have hb (z) : h z ∈ Icc 0 1 := ⟨mul_nonneg (hf.bounded z).1 (hg.bounded z).1,
    mul_le_one₀ (hf.bounded z).2 (hg.bounded z).1 (hg.bounded z).2⟩
  have hle (z) : ‖fderiv ℝ h z‖ ≤ ‖fderiv ℝ f z‖ + ‖fderiv ℝ g z‖ := by
    have hd : fderiv ℝ h z = f z • fderiv ℝ g z + g z • fderiv ℝ f z :=
      ((hf.smooth.differentiable (by simp) z).hasFDerivAt.mul (hg.smooth.differentiable (by simp) z).hasFDerivAt).fderiv
    rw [hd,add_comm ‖fderiv ℝ f z‖]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_of_nonneg (hf.bounded z).1,Real.norm_of_nonneg (hg.bounded z).1]
    exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (hf.bounded z).2)
      (mul_le_of_le_one_left (norm_nonneg _) (hg.bounded z).2)
  refine of_bound hc hb ((hf.integrable.add hg.integrable).const_mul 2) (fun z => ?_) ?_
  · simp only [Pi.add_apply,rate]
    refine (pow_le_pow_left₀ (norm_nonneg _) (hle z) 2).trans ?_
    nlinarith only [sq_nonneg (‖fderiv ℝ f z‖-‖fderiv ℝ g z‖)]
  rw [integral_const_mul,integral_add' hf.integrable hg.integrable]
  linarith only [hf.upper,hg.upper]

end LogCutoff

end
end ZilberPink.Energy.Dirichlet
