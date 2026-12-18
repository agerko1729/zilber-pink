import ZilberPink.DetectorAnalytic
import ZilberPink.PeriodFrame
import ZilberPink.TwistFlags

/-!
# Horizontality on the tensor space of weight zero

Express the moving frame relative to its value at the origin. A
matrix entry lowering the circle weight vanishes at the origin.
If the drop exceeds two, its first derivative vanishes there as
well. The product rule preserves these two bounds when the drops
are added. After the Tate twist the Hodge index is half the circle
weight, so the first derivative lowers that index by at most one.
-/

namespace ZilberPink.Coordinates.Twist

open Filter Tensor
open scoped Topology

variable {r d : ℕ}

private structure FirstOrder (v : Vec d) (l : ℤ) (f : Vec d → ℂ) : Prop where
  analytic : AnalyticAt ℂ f 0
  value : 0 < l → f 0 = 0
  deriv : 2 < l → fderiv ℂ f 0 v = 0

private theorem FirstOrder.zero (v : Vec d) (l : ℤ) : FirstOrder v l (fun _ => 0) :=
  ⟨analyticAt_const, fun _ => rfl, fun _ => by simp⟩

private theorem FirstOrder.one (v : Vec d) : FirstOrder v 0 (fun _ => 1) :=
  ⟨analyticAt_const, by omega, by omega⟩

private theorem FirstOrder.mul {v : Vec d} {f g : Vec d → ℂ} {l h : ℤ}
    (hf : FirstOrder v l f) (hg : FirstOrder v h g) :
    FirstOrder v (l + h) (fun t => f t * g t) := by
  refine ⟨hf.analytic.fun_mul hg.analytic, ?_, ?_⟩
  · intro hpos
    by_cases hl : 0 < l
    · rw [hf.value hl, zero_mul]
    · rw [hg.value (by omega), mul_zero]
  intro hpos
  rw [fderiv_fun_mul hf.analytic.differentiableAt hg.analytic.differentiableAt]
  have h₁ : f 0 * fderiv ℂ g 0 v = 0 := by
    by_cases hl : 0 < l
    · rw [hf.value hl, zero_mul]
    · rw [hg.deriv (by omega), mul_zero]
  have h₂ : g 0 * fderiv ℂ f 0 v = 0 := by
    by_cases hh : 0 < h
    · rw [hg.value hh, zero_mul]
    · rw [hf.deriv (by omega), mul_zero]
  change f 0 * fderiv ℂ g 0 v + g 0 * fderiv ℂ f 0 v = 0
  rw [h₁, h₂, add_zero]

private theorem FirstOrder.prod {I : Type} {v : Vec d} (L : I → ℤ) (f : I → Vec d → ℂ)
    (h : ∀ i, FirstOrder v (L i) (f i)) (s : Finset I) :
    FirstOrder v (∑ i ∈ s, L i) (fun t => ∏ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using FirstOrder.one v
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi, Finset.prod_insert hi]
    exact (h i).mul ih

private theorem tangent_const_mul {S : Vec d → Mat r}
    (hS : ∀ i j, AnalyticAt ℂ (fun t => S t i j) 0) (C : Mat r) (v : Vec d) :
    tangent (fun t => C * S t) v = C * tangent S v := by
  ext i j
  simp only [tangent, Matrix.mul_apply]
  rw [fderiv_fun_sum (fun l _ => (hS l j).differentiableAt.const_mul (C i l)),
    ContinuousLinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro l _
  rw [fderiv_const_mul (hS l j).differentiableAt]
  rfl

variable {a : Fin r → ℤ} {H S : Vec d → Mat r}

private theorem relative_firstOrder (hS : HorizontalFrame a H S) (v : Vec d) (i j : Fin r) :
    FirstOrder v (2 * a j - 2 * a i) (fun t => ((S 0)⁻¹ * S t) i j) := by
  have hu := isUnit_iff_ne_zero.mpr hS.flags.self_of_nhds.1
  constructor
  · simp_rw [Matrix.mul_apply]
    exact Finset.analyticAt_fun_sum _ fun l _ => analyticAt_const.fun_mul (hS.analytic l j)
  · intro hl
    have hne : i ≠ j := by rintro rfl; omega
    rw [Matrix.nonsing_inv_mul _ hu, Matrix.one_apply, if_neg hne]
  · intro hl
    change tangent (fun t => (S 0)⁻¹ * S t) v i j = 0
    rw [tangent_const_mul hS.analytic]
    exact (mem_step_iff a (S 0) hu _ _).mp (hS.horizontal v j) i (by omega)

private theorem rho_firstOrder (m k : ℕ) (w : ℤ) (hS : HorizontalFrame a H S)
    (v : Vec d) (i j : Word r m k) :
    FirstOrder v (weight w a j - weight w a i) (fun t => rho m k ((S 0)⁻¹ * S t) i j) := by
  let b (i : Option (Fin r)) := i.elim 0 (fun l => 2 * a l - w)
  let C := fun t => (S 0)⁻¹ * S t
  have hp (i j : Option (Fin r)) : FirstOrder v (b j - b i) (fun t => pad (C t) i j) := by
    rcases i with _ | i <;> rcases j with _ | j
    · exact FirstOrder.one v
    · exact FirstOrder.zero v _
    · exact FirstOrder.zero v _
    · change FirstOrder v (2 * a j - w - (2 * a i - w)) (fun t => C t i j)
      rw [show 2 * a j - w - (2 * a i - w) = 2 * a j - 2 * a i by omega]
      exact relative_firstOrder hS v i j
  have ha (i j : Slot r m) : FirstOrder v (label w a j - label w a i) (fun t => act m (C t) i j) := by
    unfold label act
    rw [← Finset.sum_sub_distrib]
    exact FirstOrder.prod _ _ (fun l => hp (i l) (j l)) Finset.univ
  have hb (l : Fin k) : FirstOrder v (label w a (j l).1 - label w a (i l).1)
      (fun t => Stack.block (act m (C t)) (i l) (j l)) := by
    unfold Stack.block
    split
    · exact ha _ _
    · exact FirstOrder.zero v _
  unfold weight rho Plucker.power
  rw [← Finset.sum_sub_distrib]
  exact FirstOrder.prod _ _ hb Finset.univ

/-- The moving tensor frame is horizontal for the weight-zero twist. -/
theorem horizontalFrame (m k : ℕ) (w : ℤ) (hS : HorizontalFrame a H S)
    (hH : ∀ᶠ t in 𝓝 (0 : Vec d), (H t).det ≠ 0) :
    HorizontalFrame (tag m k w a) (fun t => rep m k w (H t)) (fun t => rep m k w (S t)) := by
  let R := fun t => rep m k w (S t)
  have ha (i j) : AnalyticAt ℂ (fun t => R t i j) 0 := rho_analyticAt m k hS.analytic _ _
  have h₀ := hS.flags.self_of_nhds.1
  have hu : IsUnit (R 0).det := isUnit_iff_ne_zero.mpr (rep_det m k w h₀)
  refine ⟨ha, ?_, ?_⟩
  · filter_upwards [hH, hS.flags] with t ht hs
    exact ⟨rep_det m k w hs.1, step_eq m k w ht hs.1 hs.2⟩
  intro v j
  apply (mem_step_iff (tag m k w a) (R 0) hu _ _).mpr
  intro i hi
  change ((R 0)⁻¹ * tangent R v) i j = 0
  have he : (fun t => (R 0)⁻¹ * R t) = (fun t => rep m k w ((S 0)⁻¹ * S t)) := by
    funext t
    rw [rep_mul, rep_inv m k w h₀]
  rw [← tangent_const_mul ha, he]
  apply (rho_firstOrder m k w hS v (idx r m k w i) (idx r m k w j)).deriv
  rw [← tag_eq, ← tag_eq]
  omega

end ZilberPink.Coordinates.Twist
