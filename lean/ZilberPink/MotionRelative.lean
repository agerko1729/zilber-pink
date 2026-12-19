import ZilberPink.ZVComplex
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Relative derivative bounds for positive weights
-/

namespace ZilberPink.Energy.Motion

open Function Set Filter
open scoped Topology
noncomputable section

variable {ι : Type*} {x : ℂ} {C D : ℝ} {f g : ℂ → ℝ}

/-- A relative derivative bound at a single point. -/
structure Rel (x : ℂ) (C : ℝ) (f : ℂ → ℝ) : Prop where
  nonneg : 0 ≤ f x
  diff : DifferentiableAt ℝ f x
  bound : ∀ v : ℂ, ‖v‖ ≤ 1 → |fderiv ℝ f x v| ≤ C * f x

namespace Rel

theorem mono (h : Rel x C f) (he : C ≤ D) : Rel x D f :=
  ⟨h.nonneg,h.diff,fun v hv => (h.bound v hv).trans (mul_le_mul_of_nonneg_right he h.nonneg)⟩

theorem congr (h : Rel x C f) (he : g =ᶠ[𝓝 x] f) : Rel x C g :=
  ⟨he.eq_of_nhds ▸ h.nonneg,h.diff.congr_of_eventuallyEq he,
    fun v hv => by rw [he.eq_of_nhds,he.fderiv_eq]; exact h.bound v hv⟩

theorem const {a : ℝ} (h : 0 ≤ a) : Rel x 0 (fun _ => a) :=
  ⟨h,differentiableAt_const _,fun _ _ => by simp⟩

theorem add (hf : Rel x C f) (hg : Rel x C g) : Rel x C (fun z => f z+g z) := by
  refine ⟨add_nonneg hf.nonneg hg.nonneg,hf.diff.add hg.diff,fun v hv => ?_⟩
  rw [(hf.diff.hasFDerivAt.fun_add hg.diff.hasFDerivAt).fderiv,mul_add]
  exact (abs_add_le _ _).trans (add_le_add (hf.bound v hv) (hg.bound v hv))

theorem mul (hf : Rel x C f) (hg : Rel x D g) : Rel x (C+D) (fun z => f z*g z) := by
  refine ⟨mul_nonneg hf.nonneg hg.nonneg,hf.diff.mul hg.diff,fun v hv => ?_⟩
  rw [(hf.diff.hasFDerivAt.fun_mul hg.diff.hasFDerivAt).fderiv]
  change |f x * fderiv ℝ g x v + g x * fderiv ℝ f x v| ≤ _
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hf.nonneg,abs_of_nonneg hg.nonneg]
  nlinarith only [mul_le_mul_of_nonneg_left (hg.bound v hv) hf.nonneg,
    mul_le_mul_of_nonneg_left (hf.bound v hv) hg.nonneg]

theorem inv (hf : Rel x C f) (hh : f x ≠ 0) : Rel x C (fun z => (f z)⁻¹) := by
  have hd := (hasDerivAt_inv hh).comp_hasFDerivAt x hf.diff.hasFDerivAt
  refine ⟨inv_nonneg.mpr hf.nonneg,hd.differentiableAt,fun v hv => ?_⟩
  change |fderiv ℝ (Inv.inv ∘ f) x v| ≤ _
  rw [hd.fderiv]
  change |-(f x ^ 2)⁻¹ * fderiv ℝ f x v| ≤ C*(f x)⁻¹
  rw [abs_mul,abs_neg,abs_of_nonneg (by positivity : 0 ≤ (f x^2)⁻¹)]
  apply (mul_le_mul_of_nonneg_left (hf.bound v hv) (by positivity)).trans_eq
  field_simp

theorem sum (s : Finset ι) {f : ι → ℂ → ℝ} (hf : ∀ i ∈ s, Rel x C (f i)) :
    Rel x C (fun z => ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨le_rfl,differentiableAt_const _,fun _ _ => by simp⟩
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (by simp)).add (ih fun j hj => hf j (by simp [hj]))

theorem log (hf : Rel x C f) (hh : 0 < f x) (v : ℂ) (hv : ‖v‖ ≤ 1) :
    |fderiv ℝ (fun z => Real.log (f z)) x v| ≤ C := by
  rw [(hf.diff.hasFDerivAt.log hh.ne').fderiv]
  change |(f x)⁻¹ * fderiv ℝ f x v| ≤ C
  rw [abs_mul,abs_inv,abs_of_pos hh,inv_mul_le_iff₀ hh,mul_comm]
  exact hf.bound v hv

end Rel

end
end ZilberPink.Energy.Motion
