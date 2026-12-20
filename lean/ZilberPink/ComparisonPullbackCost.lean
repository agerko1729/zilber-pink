import ZilberPink.ComparisonCostFiber
import ZilberPink.IsogenyHeightPairCost

/-!
# Arithmetic cost of algebraic values of fixed rational functions

Coefficients may be arbitrary complex numbers. Only the
particular value, and the argument, need to be algebraic.
-/

namespace ZilberPink.Precision

open Coordinates MvPolynomial
noncomputable section

variable {n d u : ℕ}

theorem arithmetic_ratio_cost (P D : MvPolynomial (Fin n) ℂ) :
    ∃ C : ℕ, ∀ {t : Vec n} {d h : ℕ}, Locus.ArithmeticCost t d h → eval t D ≠ 0 →
      ∀ {w : ℂ}, IsAlgebraic ℚ w → w = eval t P / eval t D →
        Locus.ArithmeticCost (fun _ : Fin 1 => w) (C*d) (C*(1+h)) := by
  let q := X (0 : Fin (n+1)) * rename Fin.succ D - rename Fin.succ P
  obtain ⟨C,hC⟩ := algebraic_fiber_cost {q}
  refine ⟨C,fun {t d h} ht hn {w} hw he => ?_⟩
  have eq (z : ℂ) : eval (Fin.cons z t) q = 0 ↔ z = w := by
    rw [he,eq_div_iff hn]
    simp only [q,map_sub,map_mul,eval_X,Fin.cons_zero,eval_rename,sub_eq_zero]
    rfl
  apply hC ht hw
  · rintro _ rfl
    exact (eq w).mpr rfl
  exact ⟨w+1,hw.add isAlgebraic_one,q,Set.mem_singleton _,fun h => (add_ne_left.mpr one_ne_zero) ((eq _).mp h)⟩

theorem Locus.ArithmeticCost.of_coordinates {x : Vec n} (hn : 0 < n)
    (h : ∀ i, ArithmeticCost (fun _ : Fin 1 => x i) d u) : ArithmeticCost x (d^n) u := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hz : n = 0
    · subst n
      have he : (fun _ : Fin 1 => x 0) = x := funext fun i => congrArg x (Subsingleton.elim 0 i)
      simpa only [Nat.zero_add,pow_one,he] using h 0
    obtain ⟨E,hE,hg,hm,hd,hE'⟩ := ih (x:=Fin.tail x) (by omega) (fun i => h i.succ)
    obtain ⟨F,hF,_,hm',hd',hF'⟩ := h 0
    letI := hE
    letI := hF
    let A := E ⊔ F
    letI : NumberField A := NumberField.of_module_finite ℚ _
    refine ⟨A,inferInstance,hg.trans le_sup_left,?_,?_,?_⟩
    · exact Fin.forall_fin_succ.mpr ⟨(show F ≤ A from le_sup_right) (hm' 0),
        fun i => (show E ≤ A from le_sup_left) (hm i)⟩
    · rw [pow_succ]
      exact (IntermediateField.finrank_sup_le E F).trans (Nat.mul_le_mul hd hd')
    intro K hK he v hv i
    letI := hK
    induction i using Fin.cases with
    | zero => exact hF' K (le_sup_right.trans he) (fun _ => v 0) (funext fun _ => congrFun hv 0) 0
    | succ i => exact hE' K (le_sup_left.trans he) (Fin.tail v) (funext fun j => congrFun hv j.succ) i

end
end ZilberPink.Precision
