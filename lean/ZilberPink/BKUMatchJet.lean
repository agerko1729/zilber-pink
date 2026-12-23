import ZilberPink.BKUMatchSegment
import ZilberPink.HeckeExcessJets
import ZilberPink.ArithmeticRetractHorizontal

/-!
# Algebraic tests for matching all orders from a single initial state
-/

/-!
## Rational differential expressions on a punctured line
-/

namespace ZilberPink.CurveMatch

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates Fuchsian
open scoped Matrix.Norms.Frobenius
variable {r : ℕ} {P Q : Finset ℂ} {A B : ℂ → Mat r}

open Legendre.HeckeExcess

variable {U I J : Type} {v : U → ℂ → I → ℂ} {f : U → ℂ → ℂ}

theorem expr_sum (s : Finset J) {g : J → U → ℂ → ℂ} (h : ∀ j, Expr v (g j)) :
    Expr v (fun u t => ∑ j ∈ s, g j u t) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using Expr.scalar (v:=v) 0
  | insert j s hj ih => simpa only [Finset.sum_insert hj] using (h j).add ih

theorem expr_matrix_mul {n m : ℕ} {F : U → ℂ → Retract.Rect n r} {G : U → ℂ → Retract.Rect r m}
    (hF : ∀ i j, Expr v (fun u t => F u t i j)) (hG : ∀ i j, Expr v (fun u t => G u t i j)) (i : Fin n) (j : Fin m) :
    Expr v (fun u t => (F u t * G u t) i j) := by
  simp only [Matrix.mul_apply]
  exact expr_sum Finset.univ (fun k => (hF i k).mul (hG k j))

theorem expr_eval (hf : Expr v f) (p : Polynomial ℂ) : Expr v (fun u t => p.eval (f u t)) := by
  induction p using Polynomial.induction_on' with
  | add p q ih jh => simpa only [Polynomial.eval_add] using ih.add jh
  | monomial n a => simpa only [Polynomial.eval_monomial] using (Expr.scalar a).mul (hf.pow n)

theorem expr_poles (hf : Expr v f) (P : Finset ℂ) : Expr v (fun u t => poles P (f u t)) := by
  classical
  unfold poles
  induction P using Finset.induction with
  | empty => simpa using Expr.scalar (v:=v) 1
  | insert j s hj ih => simpa only [Finset.prod_insert hj] using (hf.sub (Expr.scalar j)).mul ih

theorem expr_regular (hA : Regular P A) (hf : Expr v f) (ha : ∀ u, ContinuousAt (f u) 0)
    (hm : ∀ u, f u 0 ∉ P) (i j : Fin r) : Expr v (fun u t => A (f u t) i j) := by
  obtain ⟨N,p,hp⟩ := hA
  have ht := ((expr_poles hf P).pow N).inv (fun u => pow_ne_zero _ ((poles_ne_zero ..).mpr (hm u)))
  refine ((expr_eval hf (p i j)).mul ht).congr fun u => ?_
  filter_upwards [(ha u).eventually (P.finite_toSet.isClosed.isOpen_compl.mem_nhds (hm u))] with t ht
  rw [hp _ ht,div_eq_mul_inv]

end
end ZilberPink.CurveMatch

/-! ## Transfer of the jet equations -/

namespace ZilberPink.CurveMatch

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates Fuchsian
open scoped Matrix.Norms.Frobenius
variable {r n : ℕ} {P Q : Finset ℂ} {A : ℂ → Mat r} {B : ℂ → Mat n}

open Legendre.HeckeExcess
variable {i : Fin n} {j : Fin r}
local notation "D" => Segment P Q A B i j

local notation "E" => Expr (fun H : Segment P Q A B i j => Segment.run H)

theorem Segment.analytic_run (H : D) (b : Index r n) : AnalyticAt ℂ (fun t => H.run t b) 0 := by
  rcases b with b | ⟨k,l⟩
  · fin_cases b
    · exact H.ax
    exact analyticAt_const.add analyticAt_id
  exact ((Matrix.entryLinearMap ℂ ℂ k l).toContinuousLinearMap.analyticAt _).comp H.aT

variable (ha : Regular P A) (hb : Regular Q B) (hc : ∀ z ∉ P, AnalyticAt ℂ A z)
include ha hb hc

theorem segment_expr (b : Index r n) : E (fun H => deriv (fun t => H.run t b)) := by
  have hx : E (fun H t => H.x t) := Expr.coord (v:=fun H : D => H.run) (.inl 0)
  have hy : E (fun H t => H.y+t) := Expr.coord (v:=fun H : D => H.run) (.inl 1)
  have ht (k l) : E (fun H t => H.T t k l) := Expr.coord (v:=fun H : D => H.run) (.inr (k,l))
  have hA := expr_regular ha hx (fun H => H.ax.continuousAt) (fun H => H.hx)
  have hB := expr_regular hb hy (fun _ => continuousAt_const.add continuousAt_id) (fun H => by simpa using H.hy)
  have hl (k l) : E (fun H t => (H.T t * A (H.x t)) k l) := expr_matrix_mul ht hA k l
  have hr (k l) : E (fun H t => (B (H.y+t) * H.T t) k l) := expr_matrix_mul hB ht k l
  have hv : E (fun H => deriv H.x) := by
    refine ((hr i j).mul ((hl i j).inv (fun H => H.pivot))).congr fun H => ?_
    filter_upwards [H.speed (hc _ H.hx)] with t he
    rw [he,div_eq_mul_inv]
  rcases b with b | ⟨k,l⟩
  · fin_cases b
    · exact hv
    refine (Expr.scalar 1).congr (fun H => .of_forall fun t => ?_)
    exact ((hasDerivAt_id t).const_add H.y).deriv.symm
  refine ((hr k l).sub (hv.mul (hl k l))).congr fun H => ?_
  exact H.ode.mono fun _ hu => (Retract.derivative_entry hu k l).deriv.symm

theorem transfer {S : Set (Index r n → ℂ)} (H : D) (k : Fin n) (l : Fin r)
    (hS : ∀ v ∈ S, ∃ U : D, U.run 0 = v ∧ ∀ᶠ t in 𝓝 0, U.T t k l = 0)
    (hv : H.run 0 ∈ MvPolynomial.zeroLocus ℂ (MvPolynomial.vanishingIdeal ℂ S)) :
    ∀ᶠ t in 𝓝 0, H.T t k l = 0 := by
  have ht : E (fun U t => U.T t k l) := Expr.coord (v:=fun H : D => H.run) (.inr (k,l))
  obtain ⟨p,hp⟩ := ht.tests Segment.analytic_run (segment_expr ha hb hc)
  apply (hp H).mpr
  intro n
  apply hv
  intro z hz
  obtain ⟨U,rfl,hh⟩ := hS z hz
  exact (hp U).mp hh n

end
end ZilberPink.CurveMatch
