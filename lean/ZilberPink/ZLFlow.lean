import ZilberPink.ZLImplicit
import ZilberPink.OGDirections
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# From polynomial derivative words to the implicit germ
-/

namespace ZilberPink.Precision.Locus

open Filter MvPolynomial Coordinates Separation
open scoped Topology
noncomputable section

private theorem zero_system {I : Type} [Fintype I] (f : List I → ℂ → ℂ)
    (hf : ∀ v, AnalyticAt ℂ (f v) 0) (he : ∀ v, f v 0 = 0)
    (c : I → ℂ → ℂ) (hc : ∀ i, AnalyticAt ℂ (c i) 0)
    (hd : ∀ v, deriv (f v) =ᶠ[𝓝 0] fun z => ∑ i, c i z * f (i :: v) z) :
    ∀ᶠ z in 𝓝 0, f [] z = 0 := by
  have hj (k : ℕ) : ∀ v, iteratedDeriv k (f v) 0 = 0 := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro v
      cases k with
      | zero => simpa using he v
      | succ k =>
        rw [iteratedDeriv_succ',(hd v).iteratedDeriv_eq k,
          iteratedDeriv_fun_sum (f := fun i z => c i z * f (i :: v) z)
            (fun i _ => ((hc i).mul (hf (i :: v))).contDiffAt)]
        apply Finset.sum_eq_zero
        intro i _
        rw [iteratedDeriv_fun_mul (hc i).contDiffAt (hf (i :: v)).contDiffAt]
        exact Finset.sum_eq_zero (fun j _ => by rw [ih (k-j) (by omega),mul_zero])
  apply analyticOrderAt_eq_top.mp
  by_contra hn
  obtain ⟨k,hk⟩ := ENat.exists_nat_gt hn
  exact hk.not_ge ((natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hf [])).mpr fun j _ => hj j [])

variable {n : ℕ} {s : Finset (Fin n)} {p : PolyField n} {x : Vec n}

def tangentFields (s : Finset (Fin n)) (p : PolyField n) (i : Fin n) : PolyField n :=
  if i ∈ s then 0 else fields p i

private theorem analytic_eval (q : JetRing n) (y : Vec n) : AnalyticAt ℂ (fun z => eval z q) y :=
  AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp analyticAt_id) q

theorem Chart.derivative (L : Chart s p x) (q : JetRing n) :
    ∀ᶠ t in 𝓝 0, ∀ v, fderiv ℂ (fun y => eval (L.c y) q) t v =
      ∑ i, (directions s v i / eval (L.c t) (jac p).det) *
        eval (L.c t) (lieDerivative (tangentFields s p i) q) := by
  have he (y) : eval y (jac p).det = (atPoint p y).det := (eval y).map_det _
  have hd : eval (L.c 0) (jac p).det ≠ 0 := by rw [he,L.center]; exact L.det
  have ha := (analytic_eval (jac p).det _).comp L.analytic
  filter_upwards [L.jacobian,L.analytic.eventually_analyticAt,ha.continuousAt.eventually_ne hd]
    with t ht ha hn v
  let A := atPoint p (L.c t)
  have hh := congrArg A.adjugate.mulVec (ht v)
  rw [Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec] at hh
  change fderiv ℂ ((fun y => eval y q) ∘ L.c) t v = _
  rw [fderiv_comp _ (analytic_eval q _).differentiableAt ha.differentiableAt,
    ContinuousLinearMap.comp_apply,differential]
  have hmul : A.det * (gradient q (L.c t) ⬝ᵥ fderiv ℂ L.c t v) =
      gradient q (L.c t) ⬝ᵥ A.adjugate.mulVec (directions s v) := by
    rw [← hh,dotProduct_smul,smul_eq_mul]
  change eval (L.c t) (jac p).det ≠ 0 at hn
  rw [he] at hn ⊢
  apply mul_left_cancel₀ hn
  rw [hmul,Matrix.dotProduct_mulVec,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ s
  · have hv := (range_directions s _).mp ⟨v,rfl⟩ i hi
    rw [hv,mul_zero,zero_div,zero_mul,mul_zero]
  rw [tangentFields,if_neg hi,eval_lieDerivative,field_value]
  change (gradient q (L.c t) ⬝ᵥ A.adjugate.col i) * directions s v i =
    A.det * (directions s v i / A.det * (gradient q (L.c t) ⬝ᵥ A.adjugate.col i))
  rw [← mul_assoc,mul_div_cancel₀ _ hn,mul_comm]

theorem Chart.zero_of_words (L : Chart s p x) {q : JetRing n}
    (h : ∀ w, eval x (word (tangentFields s p) q w) = 0) :
    ∀ᶠ t in 𝓝 0, eval (L.c t) q = 0 := by
  have ha (r : JetRing n) : AnalyticAt ℂ (fun t => eval (L.c t) r) 0 :=
    (analytic_eval r _).comp L.analytic
  apply OrbitDescent.Jet.germ_of_directions (ha q)
  intro v _
  let P := word (tangentFields s p) q
  let f := fun w (z : ℂ) => eval (L.c (z • v)) (P w)
  let c := fun i (z : ℂ) => directions s v i / eval (L.c (z • v)) (jac p).det
  have hf (w) : AnalyticAt ℂ (f w) 0 := OrbitDescent.Jet.along_analytic (ha (P w)) v
  have h₀ (w) : f w 0 = 0 := by simpa only [f,zero_smul,L.center] using h w
  have hn : eval (L.c ((0 : ℂ) • v)) (jac p).det ≠ 0 := by
    rw [zero_smul,L.center,RingHom.map_det]
    exact L.det
  have hc (i) : AnalyticAt ℂ (c i) 0 :=
    analyticAt_const.div (OrbitDescent.Jet.along_analytic (ha _) v) hn
  apply zero_system f hf h₀ c hc
  intro w
  have ht := OrbitDescent.Jet.along_tendsto v
  filter_upwards [ht.eventually ((ha (P w)).eventually_analyticAt),ht.eventually (L.derivative (P w))]
    with z hz he
  have hd : HasDerivAt (fun y : ℂ => y • v) v z := by
    simpa using (hasDerivAt_id z).smul_const v
  exact (hz.differentiableAt.hasFDerivAt.comp_hasDerivAt z hd).deriv.trans (he v)

end
end ZilberPink.Precision.Locus
