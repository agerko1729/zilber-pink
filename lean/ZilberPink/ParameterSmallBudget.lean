import ZilberPink.ParameterBudget
import ZilberPink.ParameterSliceCost

/-!
# Subpower precision in a fixed coordinate dimension
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open Separation Polynomial
namespace Equation

variable {l : Filter ℕ} {u k : ℕ → ℕ}

theorem subpower_slice (n : ℕ) (h : Tendsto u l atTop) (b : Subpower l k u) :
    Subpower l (fun i => Slice.cost n (k i)) u := by
  have t := b.add h (subpower_const h 1)
  exact (((b.add h (b.mul b)).add h (((b.pow 2).mul (t.pow (n+1+1))).add h (b.mul b))).add h
    (((b.pow 2).add h (b.mul b)).add h (t.pow n)))

theorem subpower_budget (q r n : ℕ) (h : Tendsto u l atTop) (b : Subpower l k u) :
    Subpower l (fun i => budget q r n (k i)) u := by
  have c (j : ℕ) := subpower_const h j
  have two := (c 2).mul b
  have d : Subpower l (fun i => branchDegree (k i)) u := b.add h (two.mul b)
  have H := (b.add h b).add h (b.add h (c 1))
  have v : Subpower l (fun i => branchBits (k i)) u :=
    b.add h (two.mul ((H.add h ((two.mul b).add h (c 1))).add h two))
  have s : Subpower l (fun i => branchCost (k i)) u :=
    (b.add h (b.mul d)).add h (((c 2).mul d).add h (((d.add h v).mul b).mul (d.add h (c 1))))
  have t : Subpower l (fun i => spanBound (k i)) u :=
    s.add h (((s.mul s).add h (((s.add h s).add h (s.add h (c 1))).mul (s.mul s))).add h (c 1))
  have a : Subpower l (fun i => sizeBound n (k i)) u := b.add h ((c n).mul d)
  have z := (c 64).mul ((a.add h (c 2)).pow 2)
  have w : Subpower l (fun i => motionBound n (k i)) u :=
    (c 2).mul (((b.add h b).mul b).add h (b.mul (((c 1).add h t).add h z)))
  exact (((((c (1+q+r)).add h a).add h (b.pow n)).add h t).add h ((c 4).mul b)).add h w

theorem eventual_budget (q r n : ℕ) (h : Tendsto u l atTop) (b : Subpower l k u) :
    ∀ᶠ i in l, UniformAt (budget q r n (k i)) (u i) := by
  obtain ⟨C,_,ht⟩ := uniform_precision
  obtain ⟨N,hN⟩ := exists_nat_gt C
  have hc := (subpower_const h N).mul ((subpower_budget q r n h b).pow 58)
  filter_upwards [hc 1] with i hi
  rw [pow_one] at hi
  apply ht
  have hm : 0 < budget q r n (k i) := by unfold budget; omega
  refine (mul_lt_mul_of_pos_right hN (show (0:ℝ) < (budget q r n (k i) : ℝ)^58 by positivity)).trans_le ?_
  exact_mod_cast hi

end Equation
end
end ZilberPink.Energy.Characters
