import ZilberPink.CuspEquationsProject
import ZilberPink.ComplexGerms

/-!
# Holomorphic equations for a projected logarithm

The positive and negative entries of an integral projection
give two ordinary monomials. Equality after exponentiating
recovers a true branch of the logarithms, without dividing
by a monomial at a boundary point.
-/

namespace ZilberPink.Coordinates.JointCusp.OffsetProjection

open Matrix HodgeMinors Set Filter
open scoped Topology

noncomputable section

variable {k r : ℕ} {I : Type} {N : Fin k → Mat r} {v : I → Vec r}
    (P : OffsetProjection N v)

def equation (x c : Vec k) (i : Fin k) : ℂ :=
  (∏ j, x j ^ (P.entry i j).toNat) - down c i * ∏ j, x j ^ (-P.entry i j).toNat

theorem analytic_equation {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {b : E} {x c : E → Vec k}
    (hx : AnalyticAt ℂ x b) (hc : AnalyticAt ℂ c b) (i : Fin k) :
    AnalyticAt ℂ (fun t => P.equation (x t) (c t) i) b := by
  have h (m : Fin k → ℕ) : AnalyticAt ℂ (fun t => ∏ j, x t j ^ m j) b :=
    Finset.analyticAt_fun_prod _ fun j _ => (analyticAt_pi_iff.mp hx j).pow _
  exact (h _).sub ((analyticAt_cexp.comp (analyticAt_const.fun_mul (analyticAt_pi_iff.mp hc i))).fun_mul (h _))

private theorem expSum (z : Vec k) (m : Fin k → ℕ) :
    Complex.exp (turn * ∑ j, (m j:ℂ) * z j) = ∏ j, down z j ^ m j := by
  rw [Finset.mul_sum,Complex.exp_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [mul_left_comm,Complex.exp_nat_mul]
  rfl

theorem equation_iff (z c : Vec k) :
    (∀ i, P.equation (down z) c i = 0) ↔ down (P.J z) = down c := by
  rw [funext_iff]
  refine forall_congr' fun i => ?_
  let a := fun j => (P.entry i j).toNat
  let b := fun j => (-P.entry i j).toNat
  have he (j : Fin k) : (P.entry i j:ℂ) + b j = a j := by
    have h : P.entry i j + (b j:ℤ) = (a j:ℤ) := by unfold a b; omega
    exact_mod_cast h
  have hh : P.J z i + (∑ j, (b j:ℂ)*z j) = ∑ j, (a j:ℂ)*z j := by
    rw [P.formula]
    change (∑ j, (P.entry i j:ℂ)*z j) + _ = _
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [← add_mul,he]
  change (∏ j, down z j ^ a j) - down c i * (∏ j, down z j ^ b j) = 0 ↔ _
  rw [sub_eq_zero,← expSum,← expSum,← hh,mul_add,Complex.exp_add]
  exact mul_left_inj' (Complex.exp_ne_zero _)

theorem branch (z c : Vec k) (hc : P.J c = c) (he : ∀ i, P.equation (down z) c i = 0) :
    ∃ u, down u = down z ∧ P.J u = c := by
  have hd := (P.equation_iff z c).mp he
  refine ⟨z-P.J z+c,?_,by rw [map_add,map_sub,P.idempotent,sub_self,zero_add,hc]⟩
  funext i
  have he := congrFun hd i
  change Complex.exp (turn * (z i - P.J z i + c i)) = Complex.exp (turn * z i)
  unfold down at he
  rw [mul_add,mul_sub,Complex.exp_add,Complex.exp_sub,← he,div_mul_cancel₀ _ (Complex.exp_ne_zero _)]

end
end ZilberPink.Coordinates.JointCusp.OffsetProjection
