import ZilberPink.AAZRing
import ZilberPink.ZLJacobian
import ZilberPink.HeightPartial

/-!
# Rational expressions with low coefficients on families of germs
-/

namespace ZilberPink.Precision.JetFamily

open Filter Coordinates MvPolynomial Separation
open scoped Topology

variable {β J : Type} {n : ℕ} (l : Filter ℕ) (u : ℕ → ℕ) (a : β → ℕ)
    (x : β → ℂ → Vec n) (T : β → ℂ → J → ℂ)

inductive Expr : (β → ℂ → ℂ) → Prop where
  | polynomial {p : ℕ → JetRing n} (h : LowHeight l u p) :
      Expr (fun b t => eval (x b t) (p (a b)))
  | entry (i : J) : Expr (fun b t => T b t i)
  | add {f g} : Expr f → Expr g → Expr (fun b t => f b t + g b t)
  | mul {f g} : Expr f → Expr g → Expr (fun b t => f b t * g b t)
  | inv {f} : Expr f → (∀ b, f b 0 ≠ 0) → Expr (fun b t => (f b t)⁻¹)
  | congr {f g} : Expr f → (∀ b, f b =ᶠ[𝓝 0] g b) → Expr g

structure System : Prop where
  limit : Tendsto u l atTop
  base : ∀ b, AnalyticAt ℂ (x b) 0
  entry : ∀ b i, AnalyticAt ℂ (fun t => T b t i) 0
  base_eq : ∀ i, Expr l u a x T (fun b t => fderiv ℂ (x b) t 1 i)
  entry_eq : ∀ i, Expr l u a x T (fun b => deriv (fun t => T b t i))

namespace Expr

variable {l u a x T} {f : β → ℂ → ℂ}

theorem const (hu : Tendsto u l atTop) {v : ℂ} (hv : IsAlgebraic ℚ v) :
    Expr l u a x T (fun _ _ => v) := by
  classical
  have hp : LowHeight l u (fun _ => C v : ℕ → JetRing n) := by
    apply lowHeight_const hu
    intro e
    rw [coeff_C]
    split
    · exact hv
    · exact isAlgebraic_zero
  simpa only [eval_C] using (polynomial (a := a) (x := x) (T := T) hp)

theorem neg (h : Expr l u a x T f) (hu : Tendsto u l atTop) :
    Expr l u a x T (fun b t => -f b t) := by
  simpa only [neg_one_mul] using (const hu (isAlgebraic_one (R := ℚ) (A := ℂ)).neg).mul h

theorem sum {I : Type} (hu : Tendsto u l atTop) (s : Finset I) {f : I → β → ℂ → ℂ}
    (hf : ∀ i, Expr l u a x T (f i)) : Expr l u a x T (fun b t => ∑ i ∈ s, f i b t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using const hu isAlgebraic_zero
  | @insert i s hi ih => simpa only [Finset.sum_insert hi] using (hf i).add ih

theorem prod {I : Type} (hu : Tendsto u l atTop) (s : Finset I) {f : I → β → ℂ → ℂ}
    (hf : ∀ i, Expr l u a x T (f i)) : Expr l u a x T (fun b t => ∏ i ∈ s, f i b t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using const hu isAlgebraic_one
  | @insert i s hi ih => simpa only [Finset.prod_insert hi] using (hf i).mul ih

theorem pow (h : Expr l u a x T f) (hu : Tendsto u l atTop) (k : ℕ) :
    Expr l u a x T (fun b t => f b t ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using const hu isAlgebraic_one
  | succ k ih => simpa only [pow_succ] using ih.mul h

theorem analytic (h : Expr l u a x T f) (S : System l u a x T) (b : β) : AnalyticAt ℂ (f b) 0 := by
  induction h with
  | polynomial _ => exact AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp (S.base b)) _
  | entry i => exact S.entry b i
  | add _ _ hi hj => exact hi.add hj
  | mul _ _ hi hj => exact hi.mul hj
  | inv _ hn hi => exact hi.inv (hn b)
  | congr _ he hi => exact hi.congr (he b)

theorem derivative (h : Expr l u a x T f) (S : System l u a x T) :
    Expr l u a x T (fun b => deriv (f b)) := by
  induction h with
  | @polynomial p hp =>
    apply (sum S.limit Finset.univ (fun i => (polynomial (hp.pderiv S.limit i)).mul (S.base_eq i))).congr
    intro b
    filter_upwards [(S.base b).eventually_analyticAt] with t ht
    let g := fun y : Vec n => eval y (p (a b))
    have hg : AnalyticAt ℂ g (x b t) := AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp analyticAt_id) _
    change _ = fderiv ℂ (g ∘ x b) t 1
    rw [fderiv_comp _ hg.differentiableAt ht.differentiableAt,ContinuousLinearMap.comp_apply]
    exact (Locus.differential _ _ _).symm
  | entry i => exact S.entry_eq i
  | add hi hj ih jh =>
    apply (ih.add jh).congr
    intro b
    filter_upwards [(hi.analytic S b).eventually_analyticAt,(hj.analytic S b).eventually_analyticAt] with t ht ht'
    exact (deriv_fun_add ht.differentiableAt ht'.differentiableAt).symm
  | mul hi hj ih jh =>
    apply ((ih.mul hj).add (hi.mul jh)).congr
    intro b
    filter_upwards [(hi.analytic S b).eventually_analyticAt,(hj.analytic S b).eventually_analyticAt] with t ht ht'
    exact (deriv_fun_mul ht.differentiableAt ht'.differentiableAt).symm
  | inv hi hn ih =>
    apply ((ih.neg S.limit).mul ((hi.inv hn).pow S.limit 2)).congr
    intro b
    filter_upwards [(hi.analytic S b).eventually_analyticAt,(hi.analytic S b).continuousAt.eventually_ne (hn b)] with t ht ht'
    rw [deriv_fun_inv'' ht.differentiableAt ht',div_eq_mul_inv,inv_pow]
  | congr _ he ih => exact ih.congr fun b => (he b).deriv

theorem iterated (h : Expr l u a x T f) (S : System l u a x T) (k : ℕ) :
    Expr l u a x T (fun b => iteratedDeriv k (f b)) := by
  induction k with
  | zero => simpa only [iteratedDeriv_zero] using h
  | succ k ih => simpa only [iteratedDeriv_succ] using ih.derivative S

end Expr
end ZilberPink.Precision.JetFamily
