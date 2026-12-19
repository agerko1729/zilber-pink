import ZilberPink.ZVDiffeomorphism
import Mathlib.Topology.UnitInterval

/-!
# Interpolating two motions of a planar domain

A uniform bound on the difference of the derivative
from the identity keeps the straight interpolation
injective. No finiteness of the complement is needed.
-/

namespace ZilberPink.Energy.Cut

open Function Set unitInterval

variable {f g : ℂ ≃ₜ ℂ} {U : Set ℂ}

theorem plane_image_eq (he : EqOn g f Uᶜ) : g '' U = f '' U := by
  have hc : g '' Uᶜ = f '' Uᶜ := image_congr he
  rw [image_compl_eq g.bijective,image_compl_eq f.bijective] at hc
  exact compl_injective hc

private theorem displacement_le {u : ℂ → ℂ} (hd : Differentiable ℝ u)
    (hb : ∀ z, ‖fderiv ℝ u z - ContinuousLinearMap.id ℝ ℂ‖ ≤ 1/16) (x y : ℂ) :
    ‖(u x - x) - (u y - y)‖ ≤ (1/16:ℝ) * ‖x-y‖ := by
  have h (z : ℂ) : ‖fderiv ℝ (u - id) z‖ ≤ 1/16 := by
    rw [fderiv_sub (hd z) differentiableAt_id,fderiv_id]
    exact hb z
  exact convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ => (hd z).sub differentiableAt_id)
    (fun z _ => h z) (mem_univ y) (mem_univ x)

theorem exists_plane_homotopy
    (hg : Differentiable ℝ (g : ℂ → ℂ)) (hf : Differentiable ℝ (f : ℂ → ℂ))
    (hgd : ∀ z, ‖fderiv ℝ g z - ContinuousLinearMap.id ℝ ℂ‖ ≤ 1/16)
    (hfd : ∀ z, ‖fderiv ℝ f z - ContinuousLinearMap.id ℝ ℂ‖ ≤ 1/16)
    (he : EqOn g f Uᶜ) :
    ∃ H : I × ℂ → ℂ, Continuous H ∧ (∀ z, H (0,z) = g z) ∧ (∀ z, H (1,z) = f z) ∧
      ∀ t, MapsTo (fun z => H (t,z)) U (g '' U) := by
  let H := fun w : I × ℂ => (1 - (w.1:ℝ)) • g w.2 + (w.1:ℝ) • f w.2
  have hc : Continuous H := by unfold H; fun_prop
  have hi (t : I) : Injective (fun z => H (t,z)) := by
    intro x y h
    have h₁ := displacement_le hg hgd x y
    have h₂ := displacement_le hf hfd x y
    have h₃ : (1-(t:ℝ)) • ((g x-x)-(g y-y)) + (t:ℝ) • ((f x-x)-(f y-y)) = y-x := by
      change (1-(t:ℝ)) • g x + (t:ℝ) • f x = (1-(t:ℝ)) • g y + (t:ℝ) • f y at h
      simp only [Complex.real_smul,Complex.ofReal_sub,Complex.ofReal_one] at h ⊢
      linear_combination h
    have ht := norm_add_le ((1-(t:ℝ)) • ((g x-x)-(g y-y))) ((t:ℝ) • ((f x-x)-(f y-y)))
    rw [h₃,norm_sub_rev y x,norm_smul,norm_smul,Real.norm_of_nonneg t.2.1,
      Real.norm_of_nonneg (sub_nonneg.mpr t.2.2)] at ht
    apply sub_eq_zero.mp
    apply norm_le_zero_iff.mp
    nlinarith only [ht,mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr t.2.2),mul_le_mul_of_nonneg_left h₂ t.2.1]
  refine ⟨H,hc,fun z => by simp [H],fun z => by simp [H],fun t z hz => ?_⟩
  let y := g.symm (H (t,z))
  refine ⟨y,?_,g.apply_symm_apply _⟩
  by_contra h
  have hy : H (t,y) = H (t,z) := by
    change (1-(t:ℝ)) • g y + (t:ℝ) • f y = H (t,z)
    rw [← he h,← add_smul,sub_add_cancel,one_smul]
    exact g.apply_symm_apply _
  exact h ((hi t hy).symm ▸ hz)

end ZilberPink.Energy.Cut
