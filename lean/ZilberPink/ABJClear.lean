import ZilberPink.ABFGroup

/-!
# Degree after restricting to a rational curve

Homogenize to the indicated degree by padding with
powers of a common denominator.
-/

namespace ZilberPink.Coordinates.Jets

open Filter Module MvPolynomial
open scoped Topology
noncomputable section

variable {ι : Type} [Fintype ι] {D : Polynomial ℂ} {m b : ℕ} {f : ℂ → ι → ℂ}

def CurveBound (D : Polynomial ℂ) (m : ℕ) (f : ℂ → ι → ℂ) : Prop :=
  D.natDegree ≤ m ∧ ∀ i, ∃ p : Polynomial ℂ, p.natDegree ≤ m ∧
    ∀ t, D.eval t ≠ 0 → p.eval t = f t i * D.eval t

theorem CurveBound.clear (h : CurveBound D m f) {q : MvPolynomial ι ℂ} (hq : q.totalDegree ≤ b) :
    ∃ p : Polynomial ℂ, p.natDegree ≤ b*m ∧
      ∀ t, D.eval t ≠ 0 → p.eval t = eval (f t) q * D.eval t ^ b := by
  choose P hP he using h.2
  let k := fun e : ι →₀ ℕ => ∑ i, e i
  have hk (e) (he : e ∈ q.support) : k e ≤ b := by
    have hh := (le_totalDegree he).trans hq
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hh
    exact hh
  let T := fun e : ι →₀ ℕ => (∏ i, P i ^ e i) * D^(b-k e)
  have hd (e) (he : e ∈ q.support) : (T e).natDegree ≤ b*m := by
    have hv : (∏ i, P i ^ e i).natDegree ≤ k e * m := calc
      _ ≤ ∑ i, (P i ^ e i).natDegree := Polynomial.natDegree_prod_le _ _
      _ ≤ ∑ i, e i * m := Finset.sum_le_sum fun i _ => Polynomial.natDegree_pow_le_of_le _ (hP i)
      _ = _ := (Finset.sum_mul ..).symm
    refine Polynomial.natDegree_mul_le.trans ((Nat.add_le_add hv
      (Polynomial.natDegree_pow_le_of_le _ h.1)).trans_eq ?_)
    rw [← Nat.add_mul,Nat.add_sub_of_le (hk e he)]
  let U := fun e => Polynomial.C (q.coeff e) * T e
  refine ⟨∑ e ∈ q.support, U e,Polynomial.natDegree_sum_le_of_forall_le _ _
    (fun e he => (Polynomial.natDegree_C_mul_le _ _).trans (hd e he)),fun t ht => ?_⟩
  change Polynomial.evalRingHom t (∑ e ∈ q.support, U e) = _
  rw [map_sum,eval_eq',Finset.sum_mul]
  refine Finset.sum_congr rfl fun e he' => ?_
  change (U e).eval t = _
  simp only [U,T,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_prod,
    he _ t ht,mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
  rw [mul_assoc (∏ i, f t i ^ e i),← pow_add,Nat.add_sub_of_le (hk e he'),mul_assoc]

end
end ZilberPink.Coordinates.Jets
