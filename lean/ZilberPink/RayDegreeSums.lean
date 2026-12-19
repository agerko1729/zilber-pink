import ZilberPink.RayDegreeRing

/-!
# Polynomial dependence under finite sums and products
-/

namespace ZilberPink.Coordinates.JointCusp.RayDegree

open Function Set Filter
open scoped Topology
noncomputable section

namespace Polynomial
variable {k d : ℕ} {R : ℝ} {A : Type*} {f : A → Expr k d}

theorem sum {S : Finset A} (h : ∀ i ∈ S, Polynomial (f i) R) :
    Polynomial (fun x Y => ∑ i ∈ S, f i x Y) R := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using const 0
  | insert b S hb ih =>
    simp only [Finset.sum_insert hb]
    exact (h b (Finset.mem_insert_self ..)).add (ih fun a ha => h a (Finset.mem_insert_of_mem ha))

theorem prod {S : Finset A} (h : ∀ i ∈ S, Polynomial (f i) R) :
    Polynomial (fun x Y => ∏ i ∈ S, f i x Y) R := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using const 1
  | insert b S hb ih =>
    simp only [Finset.prod_insert hb]
    exact (h b (Finset.mem_insert_self ..)).mul (ih fun a ha => h a (Finset.mem_insert_of_mem ha))

theorem pow {g : Expr k d} (h : Polynomial g R) (n : ℕ) :
    Polynomial (fun x Y => g x Y ^ n) R := by
  induction n with
  | zero => simpa only [pow_zero] using const 1
  | succ n ih => simpa only [pow_succ] using ih.mul h

end Polynomial
end
end ZilberPink.Coordinates.JointCusp.RayDegree
