import ZilberPink.ComparisonCostFiber
import ZilberPink.CMHeightBudget

/-!
# Polynomial cost of algebraic values of a complex function

Zariski closedness of the graph and algebraicity of the particular
value suffice. The graph itself may require transcendental coefficients.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set Precision MvPolynomial Legendre
noncomputable section

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n} {f : X → ℂ}

theorem ScalarEquations.algebraic_value_cost (h : M.ScalarEquations f (RingHom.id ℂ)) (j : Fin n) :
    ∃ C : ℕ, ∀ {x : X} {d u : ℕ}, M.rep x j ≠ 0 → Locus.ArithmeticCost (M.chart j x) d u →
      IsAlgebraic ℚ (f x) → Locus.ArithmeticCost (fun _ : Fin 1 => f x) (C*d) (C*(1+u)) := by
  obtain ⟨E,hE⟩ := h j
  let V := (finSuccEquiv ℂ n).symm '' E
  obtain ⟨C,hC⟩ := algebraic_fiber_cost V
  refine ⟨C,fun {x d u} hx ht hw => ?_⟩
  let t := M.chart j x
  have he (w : ℂ) : (∀ p ∈ V, eval (Fin.cons w t) p = 0) ↔ w = f x := by
    rw [hE x hx w]
    have hv (q : Polynomial (MvPolynomial (Fin n) ℂ)) :
        eval (Fin.cons w t) ((finSuccEquiv ℂ n).symm q) = q.eval₂ (eval₂Hom (RingHom.id ℂ) t) w := by
      rw [eval_eq_eval_mv_eval',AlgEquiv.apply_symm_apply,Polynomial.eval_map]
      rfl
    constructor
    · exact fun hh q hq => (hv q).symm.trans (hh _ ⟨q,hq,rfl⟩)
    rintro hh _ ⟨q,hq,rfl⟩
    exact (hv q).trans (hh q hq)
  apply hC ht hw ((he _).mpr rfl)
  refine ⟨f x+1,hw.add isAlgebraic_one,?_⟩
  by_contra! hh
  exact (add_ne_left.mpr one_ne_zero) ((he _).mp hh)

variable [IrreducibleSpace X]

theorem StableOverAlgebraics.algebraic_value_budget (hM : M.StableOverAlgebraics)
    (hf : IsClosed (M.scalarGraph f)) :
    ∃ N : ℕ, ∀ x : X, Chow.DefinedOverAlgebraics M.chow {x} → IsAlgebraic ℚ (f x) →
      Locus.ArithmeticCost (fun _ : Fin 1 => f x) (pointBudget M x ^ N) (pointBudget M x ^ N) := by
  choose c hc using (scalarEquations_of_isClosed hf).algebraic_value_cost
  obtain ⟨K,hK⟩ := Finite.exists_le c
  obtain ⟨D,hD⟩ := hM.point_cost_of_chartCost
  refine ⟨K+(D+1),fun x hx hw => ?_⟩
  obtain ⟨j,hj⟩ : ∃ j, M.rep x j ≠ 0 := by
    by_contra! he
    exact M.nonzero x (funext he)
  let b := pointBudget M x
  have hb := two_le_pointBudget M x
  have hk : c j ≤ b^K := ((hK j).trans Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_left hb _)
  have ht : c j*(1+b^D) ≤ b^(K+(D+1)) := by
    rw [pow_add]
    exact Nat.mul_le_mul hk (CM.absorb_one hb le_rfl)
  exact (hc j hj (hD x hx j hj) hw).mono ((Nat.mul_le_mul_left _ (Nat.le_add_left _ _)).trans ht) ht

end
end ZilberPink.Coordinates.ProjectiveModel
