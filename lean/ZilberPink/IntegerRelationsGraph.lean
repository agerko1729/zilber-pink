import ZilberPink.IntegerRelationsRoot

/-!
# Differentiating an integral relation on a coordinate fiber
-/

namespace ZilberPink.ArithmeticDerivation

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates

namespace IntegerRelations
open Specialization
variable {n k : ℕ} {x : Vec n} {a : Vec k} {u : ℂ}

def lift (p : Ring n) := MvPolynomial.map (algebraMap ℤ ℂ) p

theorem algebraic_lift (p : Ring n) (e) : IsAlgebraic ℚ ((lift p).coeff e) := by
  rw [lift,MvPolynomial.coeff_map]
  exact mem_algebraicClosure_iff.mp (intCast_mem _ _)

theorem eval_lift (p : Ring n) (x : Vec n) : MvPolynomial.eval x (lift p) = value x p :=
  MvPolynomial.eval_map _ _ _

def graph (idx : Fin k → Fin n) (i : Fin n) (f : Polynomial (Ring k)) : Ring n :=
  MvPolynomial.rename (Fin.cons i idx) ((MvPolynomial.finSuccEquiv ℤ k).symm f)

theorem graph_value (idx : Fin k → Fin n) (i : Fin n) (f : Polynomial (Ring k)) (x : Vec n) :
    value x (graph idx i f) = f.eval₂ (value (x ∘ idx)) (x i) := by
  change MvPolynomial.eval₂ _ _ (MvPolynomial.rename _ _) = _
  rw [MvPolynomial.eval₂_rename]
  have he : x ∘ Fin.cons i idx = Fin.cons (x i) (x ∘ idx) := by
    funext j
    cases j using Fin.cases <;> rfl
  rw [he]
  change value (Fin.cons (x i) (x ∘ idx)) _ = _
  rw [jet_cons,AlgEquiv.apply_symm_apply]

theorem graph_diff (idx : Fin k → Fin n) (i : Fin n) (f : Polynomial (Ring k)) (x v : Vec n)
    (hv : v ∘ idx = 0) :
    fderiv ℂ (fun z => MvPolynomial.eval z (lift (graph idx i f))) x v =
      f.derivative.eval₂ (value (x ∘ idx)) (x i) * v i := by
  let F := fun z => MvPolynomial.eval z (lift (graph idx i f))
  let c := fun t : ℂ => x+t • v
  have h₀ : c 0 = x := by simp [c]
  have hc : HasDerivAt c v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℂ)).smul_const v).const_add x
  have ha : AnalyticAt ℂ F x := AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp analyticAt_id) _
  have h := ha.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hc h₀.symm
  let p := f.map (value (x ∘ idx))
  have he : F ∘ c = fun t => p.eval (x i + t*v i) := by
    funext t
    have ht : c t ∘ idx = x ∘ idx := by
      change x ∘ idx + t • (v ∘ idx) = _
      rw [hv,smul_zero,add_zero]
    change MvPolynomial.eval (c t) _ = _
    rw [eval_lift,graph_value,ht,Polynomial.eval₂_eq_eval_map]
    rfl
  rw [he] at h
  have hg : HasDerivAt (fun t : ℂ => x i+t*v i) (v i) 0 := by
    simpa only [one_mul] using ((hasDerivAt_id' (0:ℂ)).mul_const (v i)).const_add (x i)
  have hd := (p.hasDerivAt (x i + 0*v i)).comp 0 hg
  have hu := h.unique hd
  simpa only [zero_mul,add_zero,p,Polynomial.derivative_map,Polynomial.eval_map] using hu
end IntegerRelations
end
end ZilberPink.ArithmeticDerivation
