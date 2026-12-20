import ZilberPink.BoundaryPositivityArithmetic
import ZilberPink.PlaneFlagFrame

/-! Polynomials of uniformly finite degree with regular coefficients
on the arithmetic relation chart. -/

namespace ZilberPink.Fuchsian.BoundaryFamily

open Filter Set Coordinates ArithmeticKernel PlaneFlag
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {n h r : ℕ} {x : Vec h} {C : Specialization.Chart x n}

structure Poly (C : Specialization.Chart x n) (f : Vec n → Polynomial ℂ) : Prop where
  coeff : ∀ i, RegularOverAlgebraics C.g (fun t => (f t).coeff i)
  bound : ∃ D : ℕ, ∀ t, (f t).natDegree ≤ D

namespace Poly

variable {f g : Vec n → Polynomial ℂ} {a : Vec n → ℂ}
open Polynomial

theorem monomial (ha : RegularOverAlgebraics C.g a) (k : ℕ) :
    Poly C (fun t => Polynomial.monomial k (a t)) := by
  refine ⟨fun i => ?_,k,fun t => natDegree_monomial_le _⟩
  simp only [coeff_monomial]
  split_ifs
  · exact ha
  simpa using regular_rat (C:=C) 0

theorem constant (ha : RegularOverAlgebraics C.g a) : Poly C (fun t => Polynomial.C (a t)) :=
  monomial ha 0

theorem sum {I : Type} (S : Finset I) {p : I → Vec n → Polynomial ℂ} (hp : ∀ i, Poly C (p i)) :
    Poly C (fun t => ∑ i ∈ S, p i t) := by
  choose D hD using fun i => (hp i).bound
  refine ⟨fun k => ?_,S.sup D,fun t => natDegree_sum_le_of_forall_le _ _ fun i hi =>
    (hD i t).trans (Finset.le_sup hi)⟩
  simp only [finsetSum_coeff]
  exact RegularOverAlgebraics.sum S fun i => (hp i).coeff k

theorem mul (hf : Poly C f) (hg : Poly C g) : Poly C (fun t => f t * g t) := by
  obtain ⟨d,hd⟩ := hf.bound
  obtain ⟨e,he⟩ := hg.bound
  refine ⟨fun i => ?_,d+e,fun t => natDegree_mul_le.trans (Nat.add_le_add (hd t) (he t))⟩
  simp only [coeff_mul]
  exact RegularOverAlgebraics.sum _ fun k => (hf.coeff k.1).mul (hg.coeff k.2)

theorem divX (hf : Poly C f) : Poly C (fun t => (f t).divX) := by
  obtain ⟨d,hd⟩ := hf.bound
  exact ⟨fun i => by simpa only [coeff_divX] using hf.coeff (i+1),d,fun t => natDegree_divX_le.trans (hd t)⟩

theorem power (hf : Poly C f) (k : ℕ) : Poly C (fun t => f t ^ k) := by
  induction k with
  | zero => simpa using constant (regular_rat (C:=C) 1)
  | succ k ih => simpa only [pow_succ] using ih.mul hf

theorem comp (hf : Poly C f) (hg : Poly C g) : Poly C (fun t => (f t).comp (g t)) := by
  obtain ⟨d,hd⟩ := hf.bound
  have he (t) : (f t).comp (g t) = ∑ i ∈ Finset.range (d+1), Polynomial.C ((f t).coeff i) * g t ^ i := by
    apply Polynomial.funext
    intro z
    simp only [eval_comp,eval_finsetSum,eval_mul,eval_C,eval_pow]
    exact eval_eq_sum_range' (Nat.lt_succ_of_le (hd t)) _
  simp_rw [he]
  exact sum _ fun i => (constant (hf.coeff i)).mul (hg.power i)

theorem analytic (hf : Poly C f) (z : ℂ) : AnalyticAt ℂ (fun t : ℂ × Vec n => (f t.2).eval t.1) (z,0) := by
  obtain ⟨d,hd⟩ := hf.bound
  have he (t : ℂ × Vec n) := eval_eq_sum_range' (Nat.lt_succ_of_le (hd t.2)) t.1
  simp_rw [he]
  exact Finset.analyticAt_fun_sum _ fun i _ =>
    (((hf.coeff i).analyticAt C.analytic).comp_of_eq analyticAt_snd rfl).fun_mul (analyticAt_fst.pow i)

end Poly

def PolyFrame (C : Specialization.Chart x n) (B : Vec n → PolMat r) := ∀ i j, Poly C (fun t => B t i j)

namespace PolyFrame
variable {B D : Vec n → PolMat r}

theorem analytic (hB : PolyFrame C B) (z : ℂ) :
    AnalyticAt ℂ (fun t : ℂ × Vec n => evaluate (B t.2) t.1) (z,0) :=
  analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr fun j => (hB i j).analytic z

theorem regular (hB : PolyFrame C B) : ArithmeticKernel.Regular C (fun t => evaluate (B t) 0) := by
  intro i j
  change RegularOverAlgebraics C.g (fun t => (B t i j).eval 0)
  simp_rw [←Polynomial.coeff_zero_eq_eval_zero]
  exact (hB i j).coeff 0

theorem mul (hB : PolyFrame C B) (hD : PolyFrame C D) : PolyFrame C (fun t => B t * D t) :=
  fun i j => Poly.sum Finset.univ fun k => (hB i k).mul (hD k j)

end PolyFrame
end
end ZilberPink.Fuchsian.BoundaryFamily
