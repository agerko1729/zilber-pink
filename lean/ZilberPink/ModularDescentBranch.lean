import ZilberPink.ModularDescentOrdinary
import ZilberPink.LegendreGraphConjugacy

/-!
# Jets of the local Legendre parameter at an algebraic ordinary point
-/

namespace ZilberPink.Legendre.ModularDescent

open Filter Set Coordinates Fuchsian MvPolynomial OrbitDescent.Jet
open scoped Topology
noncomputable section

private abbrev Plane := MvPolynomial (Fin 2) ℂ

private def coeff (p : Polynomial ℂ) : Plane := ∑ i ∈ Finset.range (p.natDegree+1), C (p.coeff i) * X 0 ^ i

private def equation (p q : Polynomial ℂ) : Plane :=
  coeff p * (X 1 ^ 2 * (1-X 1) ^ 2) - coeff q * (256 * (1-X 1+X 1^2)^3)

private theorem value (p q : Polynomial ℂ) (a b : ℂ) (hb : b ∉ twice) :
    eval ![a,b] (equation p q) = (p.eval a - q.eval a * jInvariant b) * (b^2*(1-b)^2) := by
  have he (p : Polynomial ℂ) : eval ![a,b] (coeff p) = p.eval a := by
    simp only [coeff,map_sum,map_mul,map_pow,eval_C,eval_X,Matrix.cons_val_zero,Polynomial.eval_eq_sum_range]
  have hh : b ≠ 0 ∧ b ≠ 1 := by simpa [twice] using hb
  have hd := mul_ne_zero (pow_ne_zero 2 hh.1) (pow_ne_zero 2 (sub_ne_zero.mpr hh.2.symm))
  simp only [equation,map_sub,map_mul,map_pow,map_add,map_one,map_ofNat,eval_X,he,Matrix.cons_val_one,
    Matrix.cons_val_zero,jInvariant,sub_mul,mul_assoc,div_mul_cancel₀ _ hd]

private theorem fixed {p q : Polynomial ℂ} (hp : ∀ k, IsAlgebraic ℚ (p.coeff k))
    (hq : ∀ k, IsAlgebraic ℚ (q.coeff k)) (σ : ArithmeticAut) :
    (equation p q).map σ.toRingHom = equation p q := by
  have hc (p : Polynomial ℂ) (hh : ∀ i, IsAlgebraic ℚ (p.coeff i)) :
      (coeff p).map σ.toRingHom = coeff p := by
    have he (i) : σ.toRingHom (p.coeff i) = p.coeff i := σ.fix (hh i)
    simp only [coeff,map_sum,map_mul,map_pow,map_C,map_X,he]
  simp only [equation,map_sub,map_mul,map_pow,map_add,map_one,map_ofNat,map_X,hc p hp,hc q hq]

private theorem simple {p q : Polynomial ℂ} {a b : ℂ} (hb : b ∉ twice)
    (hq : q.eval a ≠ 0) (hd : deriv jInvariant b ≠ 0) (he : p.eval a = q.eval a * jInvariant b) :
    eval ![a,b] (pderiv 1 (equation p q)) ≠ 0 := by
  have ha : AnalyticAt ℂ (fun z : ℂ => z^2 * (1-z)^2) b := by fun_prop
  have hh : b ≠ 0 ∧ b ≠ 1 := by simpa [twice] using hb
  have hm := mul_ne_zero (pow_ne_zero 2 hh.1) (pow_ne_zero 2 (sub_ne_zero.mpr hh.2.symm))
  have ht := (((analytic_invariant hb).differentiableAt.hasDerivAt.const_mul (q.eval a)).const_sub (p.eval a)).mul
    ha.differentiableAt.hasDerivAt
  have hu := ht.congr_of_eventuallyEq ((twice.finite_toSet.isClosed.isOpen_compl.eventually_mem hb).mono
    fun t h => value p q a t h)
  have hv := (PlaneGraph.hasDerivAt_value (equation p q) (hasDerivAt_const b a) (hasDerivAt_id b)).unique hu
  simp only [id_eq,mul_zero,mul_one,zero_add,he,sub_self,zero_mul,add_zero] at hv
  rw [hv]
  exact mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero hq hd)) hm

theorem branch_ode {p q : Polynomial ℂ} (hp : ∀ k, IsAlgebraic ℚ (p.coeff k))
    (hq : ∀ k, IsAlgebraic ℚ (q.coeff k)) {x : ℂ} (hx : IsAlgebraic ℚ x) {y : ℂ → ℂ}
    (hy : AnalyticAt ℂ y 0) (hm : y 0 ∉ twice) (hn : q.eval x ≠ 0) (hd : deriv jInvariant (y 0) ≠ 0)
    (he : ∀ᶠ t in 𝓝 0, p.eval (x+t) = q.eval (x+t) * jInvariant (y t)) (σ : ArithmeticAut) :
    ConjugateODE σ.toRingEquiv (PlaneGraph.point x y) (PlaneGraph.point x y) := by
  have he₀ : p.eval x = q.eval x * jInvariant (y 0) := by simpa only [add_zero] using he.self_of_nhds
  have h₀ : IsAlgebraic ℚ (y 0) := by
    apply algebraic_preimage hm
    intro ρ
    have hr (p : Polynomial ℂ) (h : ∀ k, IsAlgebraic ℚ (p.coeff k)) : ρ (p.eval x) = p.eval x := by
      simp only [Polynomial.eval_eq_sum_range,map_sum,map_mul,map_pow,ρ.fix hx,ρ.fix (h _)]
    exact mul_left_cancel₀ hn (by rw [← hr q hq,← map_mul,← he₀,hr p hp,hr q hq,he₀])
  let f := equation p q
  have hg : ∀ᶠ t in 𝓝 0, eval ![x+t,y t] f = 0 := by
    filter_upwards [he,hy.continuousAt.eventually (twice.finite_toSet.isClosed.isOpen_compl.eventually_mem hm)] with t h ht
    rw [show f = equation p q from rfl,value _ _ _ _ ht,h,sub_self,zero_mul]
  have hv := simple hm hn hd he₀
  have hstart : ∀ i, σ.toRingEquiv (PlaneGraph.point x y 0 i) = PlaneGraph.point x y 0 i := by
    intro i
    fin_cases i
    · change σ (x+0) = x+0
      rw [add_zero,σ.fix hx]
    exact σ.fix h₀
  have ha := analyticAt_pi_iff.mp (PlaneGraph.analytic_point (x:=x) hy)
  refine ⟨ha,ha,hstart,?_⟩
  intro i
  fin_cases i
  · have h (t) : deriv (fun z : ℂ => x+z) t = 1 := ((hasDerivAt_id t).const_add x).deriv
    exact (RationalPair.const (σ:=σ.toRingEquiv) (x:=PlaneGraph.point x y) (y:=PlaneGraph.point x y) 1).congr
      (.of_forall fun t => (h t).symm) (.of_forall fun t => (map_one _).trans (h t).symm)
  have hu := PlaneGraph.velocity f hy hg hv
  have hv' : eval (PlaneGraph.point x y 0) (pderiv 1 f) ≠ 0 := by simpa [PlaneGraph.point,f] using hv
  have ht := RationalPair.ratio hstart (-(pderiv 0 f)) (pderiv 1 f) hv'
  have hf : f.map σ.toRingHom = f := fixed hp hq σ
  rw [map_neg (MvPolynomial.map σ.toRingHom),← pderiv_map,← pderiv_map,hf] at ht
  exact ht.congr hu.symm hu.symm

end
end ZilberPink.Legendre.ModularDescent
