import ZilberPink.RelativePuncturesBranches
import ZilberPink.AALDescent

/-!
# A principal open of good punctured lines

Preserving the support of the resultant for every derivative
preserves all counts. Its coefficients commute with arithmetic
conjugation if the given family does.
-/

namespace ZilberPink.PathCover.PolynomialOpen

open Coordinates Coordinates.ProjectiveModel RootElimination MvPolynomial Filter
open scoped Topology

noncomputable section

variable {n : ℕ} (f : Polynomial (Poly n))

def Covariant : Prop :=
  ∀ (σ : ArithmeticAut) (x : Vec n), f.map (eval (σ ∘ x)) = (f.map (eval x)).map σ.toRingHom

private def test {R : Type*} [CommRing R] (d : ℕ) (p : Polynomial R) (k : ℕ) : MvPolynomial Unit R :=
  rootTest d d p (fun _ => Polynomial.derivative^[k] p)

private theorem test_map {R S : Type*} [CommRing R] [CommRing S] (e : R →+* S)
    (d : ℕ) (p : Polynomial R) (k : ℕ) :
    MvPolynomial.map e (test d p k) = test d (p.map e) k := by
  rw [test,map_rootTest,test,Polynomial.iterate_derivative_map]

private def guard (k : ℕ) : Poly n :=
  ∏ m ∈ (test f.natDegree f k).support, (test f.natDegree f k).coeff m

private theorem guard_ne (k : ℕ) : guard f k ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ h => mem_support_iff.mp h

private theorem guard_map (ha : Covariant f) (σ : ArithmeticAut) (x : Vec n) (k : ℕ) :
    eval (σ ∘ x) (guard f k) = σ (eval x (guard f k)) := by
  have he : MvPolynomial.map (eval (σ ∘ x)) (test f.natDegree f k) =
      MvPolynomial.map σ.toRingHom (MvPolynomial.map (eval x) (test f.natDegree f k)) := by
    rw [test_map,ha σ x,test_map,test_map]
  unfold guard
  rw [map_prod,map_prod,map_prod]
  apply Finset.prod_congr rfl
  intro i _
  have h := congrArg (coeff i) he
  simp only [coeff_map] at h
  exact h

private theorem guard_count (hm : f.Monic) {x : Vec n} {k : ℕ} (hx : eval x (guard f k) ≠ 0) :
    missed (f.map (eval x)) k = (test f.natDegree f k).totalDegree := by
  let T := test f.natDegree f k
  have hs : (MvPolynomial.map (eval x) T).support = T.support := by
    rw [guard,map_prod,Finset.prod_ne_zero_iff] at hx
    ext i
    simp only [mem_support_iff,coeff_map]
    exact ⟨fun h he => h (by rw [he,map_zero]), fun h => hx i (mem_support_iff.mpr h)⟩
  have he : (MvPolynomial.map (eval x) T).totalDegree = T.totalDegree := by rw [totalDegree,totalDegree,hs]
  unfold T at he
  rw [test_map] at he
  rw [← he]
  exact (rootTest_degree (hm.map _) (hm.natDegree_map _) (fun _ =>
    ((Polynomial.natDegree_iterate_derivative _ k).trans (Nat.sub_le _ _)).trans_eq (hm.natDegree_map _))).symm

private theorem good_prod_guard (hm : f.Monic) :
    ∀ x, eval x (∏ k : Fin f.natDegree, guard f k.val) ≠ 0 → x ∈ good f := by
  let p := ∏ k : Fin f.natDegree, guard f k.val
  change ∀ x, eval x p ≠ 0 → _
  intro x hx
  have h (y : Vec n) (hy : eval y p ≠ 0) (k : Fin f.natDegree) : eval y (guard f k.val) ≠ 0 := by
    unfold p at hy
    rw [map_prod,Finset.prod_ne_zero_iff] at hy
    exact hy k (Finset.mem_univ _)
  apply good_of_missed hm
  filter_upwards [p.continuous_eval.continuousAt.eventually_ne hx] with y hy k
  rw [guard_count f hm (h y hy k),guard_count f hm (h x hx k)]

theorem exists_good_open (hm : f.Monic) :
    ∃ p : Poly n, p ≠ 0 ∧ ∀ x, eval x p ≠ 0 → x ∈ good f :=
  ⟨∏ k : Fin f.natDegree, guard f k.val,Finset.prod_ne_zero_iff.mpr (fun k _ => guard_ne f k.val),good_prod_guard f hm⟩

theorem exists_good_equation (hm : f.Monic) (ha : Covariant f) :
    ∃ p : Poly n, p ≠ 0 ∧ (∀ (σ : ArithmeticAut) x, eval (σ ∘ x) p = σ (eval x p)) ∧
      ∀ x, eval x p ≠ 0 → x ∈ good f := by
  let p := ∏ k : Fin f.natDegree, guard f k.val
  refine ⟨p,Finset.prod_ne_zero_iff.mpr (fun k _ => guard_ne f k.val),?_,good_prod_guard f hm⟩
  intro σ x
  simp only [p,map_prod,guard_map f ha]

end
end ZilberPink.PathCover.PolynomialOpen
