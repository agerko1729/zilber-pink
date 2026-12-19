import ZilberPink.MotionRelative
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Smooth inverse-distance weights at a finite configuration
-/

namespace ZilberPink.Energy.Motion

open Function Set Filter
open scoped Topology
noncomputable section

variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] (p : ι ↪ ℂ)

def sq (i : ι) (x : ℂ) := ‖x-p i‖^2

def product (s : Finset ι) (x : ℂ) := ∏ i ∈ s, sq p i x

def num (i : ι) := product p (Finset.univ.erase i)
def den (x : ℂ) := ∑ i, num p i x
def weight (i : ι) (x : ℂ) := num p i x / den p x

def radiusSq (x : ℂ) := product p Finset.univ x / den p x
def radius (x : ℂ) := Real.sqrt (radiusSq p x)

omit [Fintype ι] [Nonempty ι] [DecidableEq ι] in
theorem smooth_sq (i : ι) : ContDiff ℝ 1 (sq p i) := (contDiff_id.sub contDiff_const).norm_sq ℝ

omit [Fintype ι] [Nonempty ι] in
theorem smooth_product (s : Finset ι) : ContDiff ℝ 1 (product p s) := by
  unfold product
  induction s using Finset.induction_on with
  | empty => simpa using (contDiff_const : ContDiff ℝ 1 (fun _ : ℂ => (1:ℝ)))
  | insert i s hi ih => simp only [Finset.prod_insert hi]; exact (smooth_sq p i).mul ih

omit [Nonempty ι] in
theorem num_nonneg (i : ι) (x : ℂ) : 0 ≤ num p i x := Finset.prod_nonneg fun _ _ => sq_nonneg _

theorem den_pos (x : ℂ) : 0 < den p x := by
  obtain ⟨i,hi⟩ : ∃ i, ∀ j ≠ i, x ≠ p j := by
    by_cases he : ∃ i, p i = x
    · obtain ⟨i,rfl⟩ := he
      exact ⟨i,fun j hj => p.injective.ne hj.symm⟩
    exact ⟨Classical.arbitrary ι,fun j _ h => he ⟨j,h.symm⟩⟩
  apply Finset.sum_pos' (fun j _ => num_nonneg p j x)
  refine ⟨i,Finset.mem_univ _,Finset.prod_pos fun j hj => ?_⟩
  exact pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hi j (Finset.mem_erase.mp hj).1))) _

theorem smooth_weight (i : ι) : ContDiff ℝ 1 (weight p i) :=
  (smooth_product p _).div (ContDiff.sum fun _ _ => smooth_product p _) (fun x => (den_pos p x).ne')

theorem smooth_radiusSq : ContDiff ℝ 1 (radiusSq p) :=
  (smooth_product p _).div (ContDiff.sum fun _ _ => smooth_product p _) (fun x => (den_pos p x).ne')

theorem sum_weight (x : ℂ) : ∑ i, weight p i x = 1 := by
  simp only [weight,← Finset.sum_div]
  exact div_self (den_pos p x).ne'

theorem weight_nonneg (i : ι) (x : ℂ) : 0 ≤ weight p i x :=
  div_nonneg (num_nonneg p i x) (den_pos p x).le

theorem weight_le_one (i : ι) (x : ℂ) : weight p i x ≤ 1 :=
  (Finset.single_le_sum (fun j _ => weight_nonneg p j x) (Finset.mem_univ i)).trans_eq (sum_weight p x)

omit [Nonempty ι] in
theorem weight_mul_sq (i : ι) (x : ℂ) : weight p i x * sq p i x = radiusSq p x := by
  unfold weight num radiusSq product
  rw [div_mul_eq_mul_div,Finset.prod_erase_mul _ _ (Finset.mem_univ i)]

end
end ZilberPink.Energy.Motion
