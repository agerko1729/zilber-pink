import ZilberPink.AALGraph

/-!
# Conjugate values as linear functions of a fixed coefficient tuple
-/

namespace ZilberPink.ArithmeticOrbit

open Set Coordinates MvPolynomial
noncomputable section

variable {n : ℕ} {I : Type} [Fintype I]

theorem coefficient_tuple (P : I → MvPolynomial (Fin n) ℂ) :
    ∃ (d : ℕ) (t : Vec d), ∀ x : Vec n, (∀ j, IsAlgebraic ℚ (x j)) →
      ∃ f : I → MvPolynomial (Fin d) ℂ, (∀ i, (f i).totalDegree ≤ 1) ∧
        ∀ (σ : ArithmeticAut) i, eval (σ ∘ t) (f i) = σ (eval x (P i)) := by
  classical
  let J := Σ i, (P i).support
  let g := Fintype.equivFin J
  let t := fun k => (P (g.symm k).1).coeff (g.symm k).2.val
  have ht (i : I) (e : (P i).support) : t (g ⟨i,e⟩) = (P i).coeff e.val := by
    unfold t
    rw [g.symm_apply_apply]
  refine ⟨_,t,fun x hx => ?_⟩
  let v := fun e : Fin n →₀ ℕ => e.prod fun j k => x j ^ k
  let f := fun i => ∑ e : (P i).support, X (g ⟨i,e⟩) * C (v e.val)
  refine ⟨f,fun i => totalDegree_finsetSum_le (fun _ _ => (totalDegree_mul _ _).trans (by simp)),?_⟩
  intro σ i
  have hv (e) : σ (v e) = v e := by
    simp only [v,Finsupp.prod,map_prod,map_pow,ArithmeticAut.fix σ (hx _)]
  have he : eval x (P i) = ∑ e : (P i).support, (P i).coeff e.val * v e.val := by
    nth_rw 1 [(P i).as_sum]
    simp only [map_sum,eval_monomial]
    exact (Finset.sum_coe_sort (P i).support (fun e => (P i).coeff e * v e)).symm
  rw [he]
  simp only [f,map_sum,map_mul,eval_X,eval_C,Function.comp_apply,ht,hv]

end
end ZilberPink.ArithmeticOrbit
