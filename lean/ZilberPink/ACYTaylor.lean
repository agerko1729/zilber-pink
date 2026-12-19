import ZilberPink.ABEJetOrder
import ZilberPink.PolynomialExtension
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Taylor terms on lines in a complex affine space

A polynomial germ on a line kills every term above its
degree, evaluated at that direction.
-/

namespace ZilberPink.Fuchsian

open Filter Coordinates PrimeChart
open scoped Topology

variable {d : ℕ} {a : Vec d} {f : Vec d → ℂ} {T : FormalMultilinearSeries ℂ (Vec d) ℂ}

noncomputable def line (a v : Vec d) (z : ℂ) : Vec d := a + z • v

theorem analyticAt_line (a v : Vec d) (z : ℂ) : AnalyticAt ℂ (line a v) z :=
  analyticAt_const.add (analyticAt_id.smul analyticAt_const)

@[simp] theorem line_zero (a v : Vec d) : line a v 0 = a := by simp [line]

private theorem derivatives_eval (p : Polynomial ℂ) (j : ℕ) :
    iteratedDeriv j (fun z => p.eval z) = fun z => ((Polynomial.derivative^[j]) p).eval z := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ,ih,Function.iterate_succ_apply']
    exact funext fun z => (Polynomial.hasDerivAt _ z).deriv

theorem line_taylor_eq_zero (h : HasFPowerSeriesAt f T a) {v : Vec d} {q : Polynomial ℂ}
    (he : (f ∘ line a v) =ᶠ[𝓝 0] fun z => q.eval z) {k : ℕ} (hk : q.natDegree < k) :
    T k (fun _ => v) = 0 := by
  have ha : HasFPowerSeriesAt (fun u => f (a + u)) T 0 := by
    simpa only [sub_neg_eq_add,add_neg_cancel,add_comm _ a] using h.comp_sub (-a)
  have hh := Jets.line_derivative ha k v
  change iteratedDeriv k (f ∘ line a v) 0 = _ at hh
  rw [he.iteratedDeriv_eq k,derivatives_eval,Polynomial.iterate_derivative_eq_zero hk] at hh
  simp only [Polynomial.eval_zero] at hh
  exact (mul_eq_zero.mp hh.symm).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))

theorem taylor_polynomial (k : ℕ) (D : ContinuousMultilinearMap ℂ (fun _ : Fin k => Vec d) ℂ) (a : Vec d) :
    ∃ q : Pol d, ∀ x, D (fun _ => x-a) = MvPolynomial.eval x q := by
  classical
  let e := Pi.basisFun ℂ (Fin d)
  let p := fun j : Fin k → Fin d =>
    (∏ i, (MvPolynomial.X (j i) - MvPolynomial.C (a (j i)))) * MvPolynomial.C (D (fun i => e (j i)))
  refine ⟨∑ j, p j,fun x => ?_⟩
  have he : ∑ i, (x i - a i) • e i = x - a := by
    simpa only [e,Pi.basisFun_repr,Pi.sub_apply] using e.sum_repr (x-a)
  have hh := D.toMultilinearMap.map_sum (fun (_ : Fin k) (i : Fin d) => (x i - a i) • e i)
  simp only [he] at hh
  change D.toMultilinearMap (fun _ => x-a) = _
  rw [hh]
  simp only [p,map_sum,map_mul,map_prod,map_sub,MvPolynomial.eval_X,MvPolynomial.eval_C]
  exact Finset.sum_congr rfl fun _ _ => D.toMultilinearMap.map_smul_univ _ _

theorem polynomial_germ_of_taylor (h : HasFPowerSeriesAt f T a) {N : ℕ}
    (hz : ∀ k, N < k → ∀ v, T k (fun _ => v) = 0) :
    ∃ q : Pol d, f =ᶠ[𝓝 a] fun x => MvPolynomial.eval x q := by
  choose Q hQ using fun k => taylor_polynomial k (T k) a
  refine ⟨∑ k ∈ Finset.range (N+1), Q k,?_⟩
  filter_upwards [h.eventually_hasSum_sub] with x hx
  have he (k) (hk : k ∉ Finset.range (N+1)) : T k (fun _ => x-a) = 0 := hz k (by simpa using hk) _
  simp only [map_sum,← hQ]
  exact hx.unique (hasSum_sum_of_ne_finset_zero he)

end ZilberPink.Fuchsian
