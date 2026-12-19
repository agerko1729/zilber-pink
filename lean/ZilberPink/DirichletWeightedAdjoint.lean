import ZilberPink.DirichletWeightedMesh
import Mathlib.MeasureTheory.Group.Integral

/-!
# Transposition of a weighted mesh step
-/

namespace ZilberPink.Energy.Dirichlet.Weighted

open Function Set Metric MeasureTheory
open scoped Topology ContDiff
noncomputable section

def direction : Fin 4 → ℂ := ![1,-1,Complex.I,-Complex.I]

def coef (c : ℂ) : Fin 4 → ℝ := ![c.re,-c.re,-c.im,c.im]

def mass (c : ℂ) (s : ℝ) (i : Fin 4) : ℝ := (1+s*coef c i)^2 / 4

theorem norm_direction (i : Fin 4) : ‖direction i‖ = 1 := by fin_cases i <;> simp [direction]

theorem step_sum (c : ℂ) (f : ℂ → ℝ) (s : ℝ) (z : ℂ) :
    step c f (s,z) = ∑ i, mass c s i * f (z+s • direction i) := by
  rw [step_apply]
  simp [mass,coef,direction,Fin.sum_univ_succ,sub_eq_add_neg]
  ring

theorem step_sum_rev (c : ℂ) (f : ℂ → ℝ) (s : ℝ) (z : ℂ) :
    step (-c) f (s,z) = ∑ i, mass c s i * f (z-s • direction i) := by
  rw [step_apply]
  simp [mass,coef,direction,Fin.sum_univ_succ,sub_eq_add_neg]
  ring

theorem step_continuous {g : ℂ → ℝ} (hg : Continuous g) (c : ℂ) (s : ℝ) :
    Continuous (fun x => step c g (s,x)) := by
  simp_rw [step_apply]
  fun_prop

variable {f g : ℂ → ℝ}

theorem adjoint (hf : Continuous f) (hc : HasCompactSupport f) (hg : Continuous g) (c : ℂ) (s : ℝ) :
    (∫ x, f x * step c g (s,x)) = ∫ x, step (-c) f (s,x) * g x := by
  let u := fun i => s • direction i
  let F := fun i x => f x * (mass c s i * g (x + u i))
  have hi (i : Fin 4) : Integrable (F i) :=
    (hf.mul (continuous_const.mul (hg.comp (continuous_id.add continuous_const)))).integrable_of_hasCompactSupport hc.mul_right
  have hj (i : Fin 4) : Integrable (fun x => F i (x+ -u i)) := (hi i).comp_add_right _
  have ha (x : ℂ) : f x * step c g (s,x) = ∑ i, F i x := by rw [step_sum,Finset.mul_sum]
  have hb (x : ℂ) : step (-c) f (s,x) * g x = ∑ i, F i (x+ -u i) := by
    rw [step_sum_rev,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    simp only [F,u,← sub_eq_add_neg,sub_add_cancel]
    ring
  simp_rw [ha,hb]
  rw [integral_finsetSum _ (fun i _ => hi i),integral_finsetSum _ (fun i _ => hj i)]
  simp only [integral_add_right_eq_self]

theorem step_vanish (c : ℂ) {s r : ℝ} (hs : s ∈ Icc 0 r) {K : Set ℂ}
    (hk : cthickening r (tsupport f) ⊆ K) {x : ℂ} (hx : x ∉ K) : step c f (s,x) = 0 := by
  rw [step_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hy : x+s • direction i ∉ tsupport f := fun h => hx (hk (mem_cthickening_of_dist_le _ _ _ _ h (by
    simpa only [dist_eq_norm,sub_add_cancel_left,norm_neg,norm_smul,norm_direction,mul_one,
      Real.norm_of_nonneg hs.1] using hs.2)))
  rw [image_eq_zero_of_notMem_tsupport hy,mul_zero]

theorem set_adjoint (hf : Continuous f) (hc : HasCompactSupport f) (hg : Continuous g)
    (c : ℂ) {s r : ℝ} (hs : s ∈ Icc 0 r) {K : Set ℂ} (hk : cthickening r (tsupport f) ⊆ K) :
    (∫ x in K, f x * step c g (s,x)) = ∫ x in K, step (-c) f (s,x) * g x := by
  have he : tsupport f ⊆ K := (self_subset_cthickening _).trans hk
  calc
    _ = ∫ x, f x * step c g (s,x) := setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hx (he h)),zero_mul]
    _ = ∫ x, step (-c) f (s,x) * g x := adjoint hf hc hg c s
    _ = _ := (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [step_vanish _ hs hk hx,zero_mul]).symm

end
end ZilberPink.Energy.Dirichlet.Weighted
