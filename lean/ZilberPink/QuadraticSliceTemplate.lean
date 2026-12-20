import ZilberPink.QuadraticSlicePoles
import ZilberPink.ComparisonCostFiber
import ZilberPink.DiskObstructionBox

/-!
# Uniform bounds on the number and arithmetic cost of deleted values

One polynomial in the parameter, the dilation and the prescribed
endpoint describes all the deleted values. Its specialization never
vanishes identically because the origin maps into the open set.
-/

namespace ZilberPink.PathCover.QuadraticSlice

open Set Coordinates PolynomialOpen AffinePrincipal MvPolynomial Precision
noncomputable section
variable {d : ℕ} {p : Poly d} (q : AffinePrincipal.region p) (a : Vec d)

def template : Poly ((d+1)+1) :=
  bind₁ (fun j => C (q.val j) + X 0 * (X (Fin.succ 0) * C (a j)) +
    X 0 ^ 2 * (X j.succ.succ - (C (q.val j) + X (Fin.succ 0) * C (a j)))) p

theorem eval_template (x : AffinePrincipal.region p) (c z : ℂ) :
    eval (Fin.cons z (Fin.cons c x.val)) (template q a) =
      eval (vector q (c • a) (endTerm q (c • a) x) z) p := by
  unfold template
  change aeval _ (bind₁ _ p) = aeval _ p
  rw [aeval_bind₁]
  congr 2
  ext j
  simp only [map_add,map_mul,map_sub,map_pow,aeval_C,aeval_X,Fin.cons_zero,Fin.cons_succ,vector,endTerm,
    Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,Algebra.algebraMap_self_apply]

theorem pole_iff (x : AffinePrincipal.region p) (c z : ℂ) :
    z ∈ poles q (c • a) (endTerm q (c • a) x) ↔ eval (Fin.cons z (Fin.cons c x.val)) (template q a) = 0 := by
  rw [eval_template]
  exact not_iff_not.mp (valid _ _ _ _)

theorem card_bound (x : AffinePrincipal.region p) (c : ℂ) :
    (poles q (c • a) (endTerm q (c • a) x)).card ≤ (template q a).totalDegree := by
  let f := specializeHead (template q a) (Fin.cons c x.val)
  have he (z : ℂ) : f.eval z = eval (Fin.cons z (Fin.cons c x.val)) (template q a) := by
    unfold f
    rw [specializeHead,← eval_eq_eval_mv_eval']
  have hn : f ≠ 0 := by
    intro h
    apply zero_valid q (c • a) (endTerm q (c • a) x)
    rw [pole_iff,← he,h,Polynomial.eval_zero]
  have ht : poles q (c • a) (endTerm q (c • a) x) = f.roots.toFinset := by
    ext z
    rw [pole_iff,Multiset.mem_toFinset,Polynomial.mem_roots hn,Polynomial.IsRoot,he]
  rw [ht]
  exact ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)).trans
    (DiskObstruction.specialize_degree _ _)

theorem cost_bound (hp : PrimeChart.ArithmeticProjection.Algebraic p)
    (hq : ∀ i, IsAlgebraic ℚ (q.val i)) (ha : ∀ i, IsAlgebraic ℚ (a i)) :
    ∃ C : ℕ, ∀ (x : AffinePrincipal.region p) (c : ℂ) {m h : ℕ},
      Locus.ArithmeticCost (Fin.cons c x.val) m h →
      ∀ z ∈ poles q (c • a) (endTerm q (c • a) x),
        Locus.ArithmeticCost (fun _ : Fin 1 => z) (C*m) (C*(1+h)) := by
  obtain ⟨C,hC⟩ := algebraic_fiber_cost {template q a}
  refine ⟨C,fun x c {m h} hx z hz => ?_⟩
  have hb (i : Fin d) : IsAlgebraic ℚ ((c • a) i) := (hx.algebraic 0).mul (ha i)
  have hs (i : Fin d) : IsAlgebraic ℚ (endTerm q (c • a) x i) := (hx.algebraic i.succ).sub ((hq i).add (hb i))
  apply hC hx (algebraic_poles q _ _ ℚ hp hq hb hs z hz)
  · rintro _ rfl
    exact (pole_iff q a x c z).mp hz
  exact ⟨0,isAlgebraic_zero,template q a,mem_singleton _,fun he => zero_valid _ _ _ ((pole_iff _ _ _ _ _).mpr he)⟩

end
end ZilberPink.PathCover.QuadraticSlice
