import ZilberPink.ImplicitRoot
import ZilberPink.RegularRelations
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Regular derivatives of an implicit coordinate

Differentiate a polynomial equation along a plot. Near a simple
root the first partial derivative is invertible. Thus a directional
derivative of the implicit coordinate is regular over the extended
tuple whenever the tail derivatives are regular over the tail.
-/

namespace ZilberPink.Coordinates

open MvPolynomial Specialization Filter
open scoped Topology

local notation "K" => algebraicClosure ℚ ℂ
variable {n d : ℕ}

/-- The polynomial chain rule with coefficients in the algebraic numbers. -/
theorem fderiv_value {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (p : MvPolynomial (Fin n) K) {h : E → Vec n} {t : E} (hh : AnalyticAt ℂ h t) (v : E) :
    fderiv ℂ (fun u => value (h u) p) t v =
      ∑ i, value (h t) (pderiv i p) * fderiv ℂ (fun u => h u i) t v := by
  have ha (p : MvPolynomial (Fin n) K) : DifferentiableAt ℂ (fun u => value (h u) p) t :=
    (AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp hh) p).differentiableAt
  induction p using MvPolynomial.induction_on with
  | C c => simp [value]
  | add p q hp hq =>
    simp only [map_add, add_mul, Finset.sum_add_distrib, fderiv_fun_add (ha p) (ha q),
      ContinuousLinearMap.add_apply, hp, hq]
  | mul_X p j hp =>
    have hx (u : E) : value (h u) (X j) = h u j := by simp [value]
    have hd := (analyticAt_pi_iff.mp hh j).differentiableAt
    simp only [pderiv_mul, map_add, map_mul, hx, add_mul, Finset.sum_add_distrib,
      fderiv_fun_mul (ha p) hd, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul, hp]
    have he : (∑ i, value (h t) p * value (h t) (pderiv i (X j)) *
        fderiv ℂ (fun u => h u i) t v) = value (h t) p * fderiv ℂ (fun u => h u j) t v := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        rw [pderiv_X_of_ne hij.symm, map_zero, mul_zero, zero_mul]
      · simp
    rw [he, add_comm, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring

theorem eval_first_partial (p : MvPolynomial (Fin (n + 1)) K) (y : Vec n) (z : ℂ) :
    value (Fin.cons z y) (pderiv 0 p) =
      (finSuccEquiv K n p).derivative.eval₂ (value y) z := by
  let h := fun w : ℂ => (Fin.cons w y : Vec (n + 1))
  have hh : AnalyticAt ℂ h z := by
    refine analyticAt_pi_iff.mpr fun i => ?_
    refine Fin.cases analyticAt_id (fun j => ?_) i
    exact analyticAt_const
  have he := fderiv_value p hh 1
  change deriv (fun w => value (Fin.cons w y) p) z = _ at he
  rw [Fin.sum_univ_succ] at he
  simp only [h, Fin.cons_zero, Fin.cons_succ, fderiv_const_apply,
    ContinuousLinearMap.zero_apply, mul_zero, Finset.sum_const_zero, add_zero,
    fderiv_fun_id, ContinuousLinearMap.id_apply, mul_one] at he
  rw [← he]
  simp_rw [value_cons]
  exact (hasDerivAt_specialized _ _ _).deriv

namespace RegularOverAlgebraics

variable {y : Vec d → Vec n} {f g : Vec d → ℂ}

/-- Add a leading coordinate without changing a regular function. -/
theorem cons (hf : RegularOverAlgebraics y f) (a : Vec d → ℂ) :
    RegularOverAlgebraics (fun t => Fin.cons (a t) (y t)) f := by
  obtain ⟨p, q, h⟩ := hf
  refine ⟨rename Fin.succ p, rename Fin.succ q, ?_⟩
  simpa only [eval₂_rename, Function.comp_def, Fin.cons_succ] using h

theorem congr (hf : RegularOverAlgebraics y f) (he : f =ᶠ[𝓝 0] g) :
    RegularOverAlgebraics y g := by
  obtain ⟨p, q, h⟩ := hf
  exact ⟨p, q, (h.and he).mono fun _ ht => ⟨ht.1.1, ht.2.symm.trans ht.1.2⟩⟩

theorem sum {I : Type*} (s : Finset I) {f : I → Vec d → ℂ}
    (hf : ∀ i, RegularOverAlgebraics y (f i)) :
    RegularOverAlgebraics y (fun t => ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using polynomial (z := y) 0
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (hf i).add ih

end RegularOverAlgebraics

/-- The direction field itself can be arbitrary. Only the directional
derivatives of the tail coordinates must be regular on the tail. -/
theorem regular_implicit_derivative (p : Polynomial (MvPolynomial (Fin n) K))
    {G : Vec d → ℂ} {h : Vec d → Vec n} {v : Vec d → Vec d}
    (hG : AnalyticAt ℂ G 0) (hh : AnalyticAt ℂ h 0)
    (he : ∀ᶠ t in 𝓝 0, p.eval₂ (value (h t)) (G t) = 0)
    (hd : p.derivative.eval₂ (value (h 0)) (G 0) ≠ 0)
    (hv : ∀ i, RegularOverAlgebraics h (fun t => fderiv ℂ h t (v t) i)) :
    RegularOverAlgebraics (fun t => Fin.cons (G t) (h t)) (fun t => fderiv ℂ G t (v t)) := by
  let x : Vec d → Vec (n + 1) := fun t => Fin.cons (G t) (h t)
  let q := (finSuccEquiv K n).symm p
  have hq : finSuccEquiv K n q = p := (finSuccEquiv K n).apply_symm_apply p
  have hx : AnalyticAt ℂ x 0 :=
    analyticAt_pi_iff.mpr fun i => Fin.cases hG (analyticAt_pi_iff.mp hh) i
  have hz : (fun t => value (x t) q) =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [he] with t ht
    simpa only [x, value_cons, hq] using ht
  let D := fun t => value (x t) (pderiv 0 q)
  have h₀ : D 0 ≠ 0 := by simpa only [D, x, eval_first_partial, hq] using hd
  have hD : ∀ᶠ t in 𝓝 0, D t ≠ 0 :=
    ((continuous_value (pderiv 0 q)).continuousAt.comp hx.continuousAt).eventually_ne h₀
  let N := fun t => ∑ i : Fin n, value (x t) (pderiv i.succ q) * fderiv ℂ h t (v t) i
  have hN : RegularOverAlgebraics x N :=
    RegularOverAlgebraics.sum Finset.univ fun i =>
      (RegularOverAlgebraics.polynomial (pderiv i.succ q)).mul ((hv i).cons G)
  have hI : RegularOverAlgebraics x (fun t => -1 / D t) := by
    refine ⟨-1, pderiv 0 q, hD.mono fun t ht => ⟨ht, ?_⟩⟩
    simp only [eval₂_neg, eval₂_one]
    rfl
  apply (hI.mul hN).congr
  filter_upwards [hz.eventuallyEq_nhds, hD, hx.eventually_analyticAt, hh.eventually_analyticAt]
    with t ht hne hxt hht
  have heq := fderiv_value q hxt (v t)
  rw [ht.fderiv_eq, fderiv_const_apply, ContinuousLinearMap.zero_apply, Fin.sum_univ_succ] at heq
  have htail (i : Fin n) : fderiv ℂ (fun t => x t i.succ) t (v t) = fderiv ℂ h t (v t) i := by
    change fderiv ℂ (fun t => h t i) t (v t) = _
    rw [fderiv_apply hht.differentiableAt]
    rfl
  simp only [htail] at heq
  change 0 = D t * fderiv ℂ G t (v t) + N t at heq
  rw [div_mul_eq_mul_div, neg_one_mul, div_eq_iff hne, mul_comm]
  exact (eq_neg_of_add_eq_zero_left heq.symm).symm

end ZilberPink.Coordinates
