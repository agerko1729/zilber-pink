import ZilberPink.ArithmeticAutomorphism

/-!
# Recovering algebraic numbers from two symmetric tests
-/

namespace ZilberPink.Fuchsian.MixedWords

open Polynomial Set
noncomputable section

theorem two : IsAlgebraic ℚ (2:ℂ) := by
  rw [← one_add_one_eq_two]
  exact isAlgebraic_one.add isAlgebraic_one

theorem four : IsAlgebraic ℚ (4:ℂ) := by
  rw [show (4:ℂ)=2*2 by norm_num];exact two.mul two

private theorem quartic {a b c d x : ℂ} (ha : IsAlgebraic ℚ a) (hb : IsAlgebraic ℚ b)
    (hc : IsAlgebraic ℚ c) (hd : IsAlgebraic ℚ d)
    (he : x^4+a*x^3+b*x^2+c*x+d=0) : IsAlgebraic ℚ x := by
  let p : Polynomial ℂ := monomial 4 1 + monomial 3 a + monomial 2 b + monomial 1 c + monomial 0 d
  have hp : p ≠ 0 := by
    intro h
    have ht := congrArg (fun q : Polynomial ℂ => q.coeff 4) h
    simp [p,coeff_monomial] at ht
  apply algebraic_of_finite_orbit
  apply p.roots.toFinset.finite_toSet.subset
  rintro _ ⟨σ,rfl⟩
  apply Multiset.mem_toFinset.mpr
  apply (mem_roots hp).mpr
  have hl := congrArg σ he
  simp only [map_add,map_mul,map_pow,map_zero,σ.fix ha,σ.fix hb,σ.fix hc,σ.fix hd] at hl
  simpa only [IsRoot,p,eval_add,eval_monomial,pow_one,pow_zero,mul_one,one_mul] using hl

private theorem first_product {u v x y : ℂ} (hu : IsAlgebraic ℚ u) (hv : IsAlgebraic ℚ v)
    (h : IsAlgebraic ℚ (x*y)) (he : IsAlgebraic ℚ (x^2+y^2-u*x-v*y)) : IsAlgebraic ℚ x := by
  refine quartic hu.neg he.neg (hv.mul h).neg (h.pow 2) ?_
  ring

theorem algebraic_product {u v x y : ℂ} (hu : IsAlgebraic ℚ u) (hv : IsAlgebraic ℚ v)
    (h : IsAlgebraic ℚ (x*y)) (he : IsAlgebraic ℚ (x^2+y^2-u*x-v*y)) :
    IsAlgebraic ℚ x ∧ IsAlgebraic ℚ y := by
  refine ⟨first_product hu hv h he,first_product hv hu (by rw [mul_comm];exact h) ?_⟩
  convert he using 1
  ring

theorem algebraic_sum {u v x y : ℂ} (hu : IsAlgebraic ℚ u) (hv : IsAlgebraic ℚ v)
    (h : IsAlgebraic ℚ (x+y)) (he : IsAlgebraic ℚ (x^2+y^2-u*x-v*y)) :
    IsAlgebraic ℚ x ∧ IsAlgebraic ℚ y := by
  let a := (v-u-2*(x+y))*(2:ℂ)⁻¹
  let b := ((x+y)^2-v*(x+y)-(x^2+y^2-u*x-v*y))*(2:ℂ)⁻¹
  have ha : IsAlgebraic ℚ a := ((hv.sub hu).sub (two.mul h)).mul two.inv
  have hb : IsAlgebraic ℚ b := (((h.pow 2).sub (hv.mul h)).sub he).mul two.inv
  have hx : IsAlgebraic ℚ x := quartic ha hb isAlgebraic_zero isAlgebraic_zero (by unfold a b;ring)
  refine ⟨hx,?_⟩
  rw [show y = (x+y)-x by ring]
  exact h.sub hx

end
end ZilberPink.Fuchsian.MixedWords
