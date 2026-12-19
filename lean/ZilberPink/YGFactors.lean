import ZilberPink.YDRadialCutoff
import Mathlib.MeasureTheory.Group.Integral

/-!
# Products of planar cutoffs

The conformal integral of the derivative norm of a
product costs at most the sum of the individual
bounds. The transition annuli need not be disjoint.
-/

namespace ZilberPink.Energy.Cutoff

open Set Filter MeasureTheory
open scoped ContDiff

noncomputable section

structure Cost (ρ f : ℂ → ℝ) (C : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  bounded : ∀ z, f z ∈ Icc 0 1
  integrable : Integrable (fun z => ρ z * ‖fderiv ℝ f z‖)
  le : (∫ z, ρ z * ‖fderiv ℝ f z‖) ≤ C

namespace Cost

variable {ρ f g : ℂ → ℝ} {C D : ℝ}

theorem mul (hf : Cost ρ f C) (hg : Cost ρ g D) (hm : Measurable ρ) (hn : ∀ z, 0 ≤ ρ z) :
    Cost ρ (fun z => f z*g z) (C+D) := by
  let h := fun z => f z*g z
  have hc : ContDiff ℝ ∞ h := hf.smooth.mul hg.smooth
  have hb (z) : h z ∈ Icc 0 1 := ⟨mul_nonneg (hf.bounded z).1 (hg.bounded z).1,
    mul_le_one₀ (hf.bounded z).2 (hg.bounded z).1 (hg.bounded z).2⟩
  have hle (z) : ρ z * ‖fderiv ℝ h z‖ ≤ ρ z * ‖fderiv ℝ f z‖ + ρ z * ‖fderiv ℝ g z‖ := by
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (hn z)
    have hd : fderiv ℝ h z = f z • fderiv ℝ g z + g z • fderiv ℝ f z :=
      ((hf.smooth.differentiable (by simp) z).hasFDerivAt.mul (hg.smooth.differentiable (by simp) z).hasFDerivAt).fderiv
    rw [hd,add_comm ‖fderiv ℝ f z‖]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_of_nonneg (hf.bounded z).1,Real.norm_of_nonneg (hg.bounded z).1]
    exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (hf.bounded z).2)
      (mul_le_of_le_one_left (norm_nonneg _) (hg.bounded z).2)
  have hi : Integrable (fun z => ρ z * ‖fderiv ℝ h z‖) :=
    (hf.integrable.add hg.integrable).mono' (hm.mul (hc.continuous_fderiv (by simp)).norm.measurable).aestronglyMeasurable
      (.of_forall fun z => by rw [Real.norm_of_nonneg (mul_nonneg (hn z) (norm_nonneg _))]; exact hle z)
  refine ⟨hc,hb,hi,(integral_mono hi (hf.integrable.add hg.integrable) hle).trans ?_⟩
  rw [integral_add' hf.integrable hg.integrable]
  exact add_le_add hf.le hg.le

theorem complement (h : Cost ρ f C) : Cost ρ (fun z => 1-f z) C := by
  have he (z : ℂ) : ‖fderiv ℝ (fun w => 1-f w) z‖ = ‖fderiv ℝ f z‖ := by
    rw [((h.smooth.differentiable (by simp) z).hasFDerivAt.const_sub 1).fderiv,norm_neg]
  refine ⟨contDiff_const.sub h.smooth,fun z => ⟨sub_nonneg.mpr (h.bounded z).2,sub_le_self _ (h.bounded z).1⟩,?_,?_⟩
  · simp_rw [he]
    exact h.integrable
  · simp_rw [he]
    exact h.le

theorem translate (p : ℂ) (h : Cost (fun z => ρ (z+p)) f C) : Cost ρ (fun z => f (z-p)) C := by
  let g := fun z => ρ (z+p) * ‖fderiv ℝ f z‖
  have hi : Integrable g := h.integrable
  have he (z : ℂ) : ρ z * ‖fderiv ℝ (fun w => f (w-p)) z‖ = g (z+(-p)) := by
    rw [fderiv_comp_sub]
    simp [g,← sub_eq_add_neg]
  refine ⟨h.smooth.comp (contDiff_id.sub contDiff_const),fun z => h.bounded _,?_,?_⟩
  · simp_rw [he]
    exact hi.comp_add_right (-p)
  · simp_rw [he]
    rw [integral_add_right_eq_self]
    exact h.le

theorem prod {I : Type*} (s : Finset I) (g : I → ℂ → ℝ)
    (h : ∀ i ∈ s, Cost ρ (g i) C) (hm : Measurable ρ) (hn : ∀ z, 0 ≤ ρ z) :
    Cost ρ (fun z => ∏ i ∈ s, g i z) (s.card*C) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.prod_empty,Finset.card_empty,Nat.cast_zero,zero_mul]
    exact ⟨contDiff_const,fun _ => ⟨zero_le_one,le_rfl⟩,by simp,by simp⟩
  | @insert i s hi ih =>
    simpa only [Finset.prod_insert hi,Finset.card_insert_of_notMem hi,Nat.cast_succ,add_mul,one_mul,add_comm C] using
      (h i (Finset.mem_insert_self ..)).mul (ih (fun j hj => h j (Finset.mem_insert_of_mem hj))) hm hn

theorem radial {a b T : ℝ} (ha : 0 < a) (hb : a < b) (hm : Measurable ρ) (hn : ∀ z, 0 ≤ ρ z)
    (h : ∀ z, ‖z‖ ∈ Icc a b → ρ z ≤ 1/(T*‖z‖)) :
    Cost ρ (Cutoff.radial a b) (2*Real.pi/T) :=
  ⟨smooth_radial ha hb,fun z => profile_mem _ _ ‖z‖,(radial_integral_le ha hb hm hn h).1,
    (radial_integral_le ha hb hm hn h).2⟩

end Cost
end
end ZilberPink.Energy.Cutoff
