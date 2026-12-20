import ZilberPink.CuspBalanceHecke
import ZilberPink.HeckeDegreePoint
import ZilberPink.ComparisonOrbitProjection
import ZilberPink.OrbitSpecialization

/-!
# Separating a Hecke orbit and measuring its least determinant
-/

namespace ZilberPink.Legendre.IsogenyHeight

open Coordinates AtInfinity CM CM.HeckeDegree MvPolynomial ArithmeticOrbit
noncomputable section

private theorem bivariate (P : Bivar) :
    ∃ p : MvPolynomial (Fin 2) ℂ, ∀ z : Vec 2, eval z p = AtInfinity.value P (z 1) (z 0) := by
  let e := fun R : Polynomial ℂ => ∑ j ∈ Finset.range (R.natDegree+1), C (R.coeff j)*X (0 : Fin 2)^j
  have he (R : Polynomial ℂ) (z : Vec 2) : eval z (e R) = R.eval (z 0) := by
    simp only [e,map_sum,map_mul,map_pow,eval_C,eval_X,Polynomial.eval_eq_sum_range]
  refine ⟨∑ i ∈ Finset.range (P.natDegree+1), e (P.coeff i) * X 1 ^ i,fun z => ?_⟩
  simp only [map_sum,map_mul,map_pow,eval_X,he,AtInfinity.value,Polynomial.eval₂_eq_sum_range]
  rfl

theorem exists_orbit_equation {n : ℕ} {x y : ℂ} (hn : 0 < n) (h : Correspondence n x y) :
    ∃ (p : MvPolynomial (Fin 2) ℂ) (z : Vec 2), Vanishes ![x,y] p ∧ eval z p ≠ 0 := by
  classical
  obtain ⟨P,hP⟩ := exists_heckePolynomial hn
  obtain ⟨p,hp⟩ := bivariate P
  obtain ⟨w,hw⟩ := (Set.finite_range (fun A : Rep n => Delta.J (frac A.mat Complex.I))).exists_notMem
  refine ⟨p,![Delta.J Complex.I + 768,w+768],fun σ => ?_,?_⟩
  · rw [hp]
    change AtInfinity.value P (σ y) (σ x) = 0
    obtain ⟨t,ht,hx,A,hA,hy⟩ := h.map hn σ.toRingEquiv
    change Delta.J t + 768 = σ x at hx
    change Delta.J (frac A t) + 768 = σ y at hy
    rw [← hx,← hy,hP t ht,add_sub_cancel_right]
    exact Node.product_vanishes hn ht A hA
  rw [hp]
  change AtInfinity.value P (w+768) (Delta.J Complex.I+768) ≠ 0
  rw [hP _ (by simp),add_sub_cancel_right,heckeProduct]
  exact Finset.prod_ne_zero_iff.mpr fun A _ => sub_ne_zero.mpr fun he => hw ⟨A,he.symm⟩

theorem index_le_orbit_degree {x y : ℂ} (ht : ¬ IsAlgebraic ℚ x ∨ ¬ IsAlgebraic ℚ y)
    {p : MvPolynomial (Fin 2) ℂ} (hn : p ≠ 0) (hv : Vanishes ![jInvariant x,jInvariant y] p) :
    matchIndex x y ≤ p.totalDegree := by
  by_cases h : 0 < matchIndex x y
  swap
  · omega
  apply le_trans (degree_of_sheet h hn ?_) (p.degreeOf_le_totalDegree 1)
  intro t ht'
  apply Specialization.eval_zero_of_conjugates _ hv
  intro f hf
  let q := f.map (algebraMap (algebraicClosure ℚ ℂ) ℂ)
  have ha (e) : IsAlgebraic ℚ (q.coeff e) := by
    unfold q
    rw [coeff_map]
    exact mem_algebraicClosure_iff.mp (f.coeff e).property
  have hh : eval ![jInvariant x,jInvariant y] q = 0 := by simpa only [q,eval_map] using hf
  simpa only [q,eval_map] using equation_on_sheet h ht ha hh t ht'

end
end ZilberPink.Legendre.IsogenyHeight
