import ZilberPink.CuspBalanceTwist

/-!
# A sufficient Newton polygon condition

Any complex polynomial strictly below the edge from (d,0) to (0,e)
may be added to the binomial. Only the two leading coefficients are
constrained, through the absolute value of their ratio under conjugation.
-/

namespace ZilberPink.Legendre.CuspBalance

open Filter CM Delta Set
open scoped Topology
noncomputable section

open AtInfinity Polynomial

def LowerWeight (d e : ℕ) (R : Bivar) : Prop :=
  ∀ i j, (R.coeff i).coeff j ≠ 0 → e*i + d*j < d*e

def binomial (d e : ℕ) (u : ℂ) (R : Bivar) : Bivar := X^d - C (C u * X^e) - R

theorem value_binomial (d e : ℕ) (u : ℂ) (R : Bivar) (x y : ℂ) :
    value (binomial d e u R) x y = x^d - u*y^e - value R x y := by
  rw [value,binomial,eval₂_sub,eval₂_sub,eval₂_C,eval₂_X_pow]
  simp [value]

variable {d e : ℕ} {R : Bivar}

theorem LowerWeight.twist (h : LowerWeight d e R) (σ : ℂ ≃+* ℂ) :
    LowerWeight d e (AtInfinity.twist σ R) := by
  intro i j hij
  apply h i j
  intro he
  apply hij
  rw [AtInfinity.twist,coeff_map]
  change ((R.coeff i).map σ.toRingHom).coeff j = 0
  rw [coeff_map,he,map_zero]

private theorem monomial_bound {i j N : ℕ} {t : ℝ} (ht : 1 ≤ t) {x y c : ℂ}
    (hx : ‖x‖ ≤ 2*t^e) (hy : ‖y‖ ≤ 2*t^d) (h : c ≠ 0 → e*i + d*j ≤ N) :
    ‖c*(x^i*y^j)‖ ≤ (‖c‖*2^(i+j))*t^N := by
  by_cases hc : c = 0
  · simp [hc]
  rw [norm_mul,norm_mul,norm_pow,norm_pow]
  calc
    _ ≤ ‖c‖*((2*t^e)^i*(2*t^d)^j) := by gcongr
    _ = (‖c‖*2^(i+j))*t^(e*i + d*j) := by simp only [mul_pow,pow_add,pow_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (h hc)) (by positivity)

theorem bound_weight (P : Bivar) (N : ℕ) (h : ∀ i j, (P.coeff i).coeff j ≠ 0 → e*i + d*j ≤ N) :
    ∃ B : ℝ, ∀ t : ℝ, 1 ≤ t → ∀ x y : ℂ, ‖x‖ ≤ 2*t^e → ‖y‖ ≤ 2*t^d → ‖value P x y‖ ≤ B*t^N := by
  let I := Fin (P.natDegree+1)
  let K := Fin (innerDegree P+1)
  let c := fun (i : I) (j : K) => (P.coeff i.val).coeff j.val
  refine ⟨∑ i : I, ∑ j : K, ‖c i j‖*2^(i.val+j.val),fun t ht x y hx hy => ?_⟩
  rw [value_eq_sum _ _ P le_rfl (degree_le_inner P),Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => monomial_bound ht hx hy (h _ _))

theorem LowerWeight.balanced (h : LowerWeight d e R) {u : ℂ} (hu : ‖u‖ = 1) :
    Balanced d e (Equation (binomial d e u R)) := by
  obtain ⟨B,hB⟩ := bound_weight R (d*e-1) (fun i j hh => Nat.le_sub_one_of_lt (h i j hh))
  refine ⟨B,fun t ht x y hx hy hp => ?_⟩
  rw [Equation,value_binomial,sub_eq_zero] at hp
  have hh := abs_norm_sub_norm_le (x^d) (u*y^e)
  rw [norm_pow,norm_mul,norm_pow,hu,one_mul,hp] at hh
  exact hh.trans (hB t ht x y hx hy)

theorem twist_binomial (σ : ℂ ≃+* ℂ) (d e : ℕ) (u : ℂ) (R : Bivar) :
    AtInfinity.twist σ (binomial d e u R) = binomial d e (σ u) (AtInfinity.twist σ R) := by
  simp [AtInfinity.twist,binomial]

theorem LowerWeight.stableBalance (h : LowerWeight d e R) {u : ℂ} (hu : ∀ σ : ℂ ≃+* ℂ, ‖σ u‖ = 1) :
    StableBalance d e (Equation (binomial d e u R)) := by
  apply stableBalance_of_twists
  intro σ
  rw [twist_binomial]
  exact (h.twist σ).balanced (hu σ)

end
end ZilberPink.Legendre.CuspBalance
