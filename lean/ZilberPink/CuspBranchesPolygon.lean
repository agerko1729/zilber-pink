import ZilberPink.CuspBalanceTwist

/-!
# Interior exponents below a polygon of cusp orders

The upper boundary is the Minkowski sum of the segments between
(d i,0) and (0,e i), translated by (p,q). Strictly below means
dominated in both coordinates by a rational point of that sum.
-/

namespace ZilberPink.Legendre.CuspBranches

open Filter CM Delta Set CuspBalance
open scoped Topology
noncomputable section

variable {I : Type} [Fintype I]

def envelope (d e : I → ℕ) (p q : ℕ) (x y : ℝ) := (x^p*y^q) * ∏ i, max (x^d i) (y^e i)

def Below (d e : I → ℕ) (p q a b : ℕ) : Prop :=
  ∃ N : ℕ, ∃ c : I → ℕ, 0 < N ∧ (∀ i, c i ≤ N) ∧
    a*N < p*N + ∑ i, d i * c i ∧ b*N < q*N + ∑ i, e i * (N-c i)

theorem envelope_pos (d e : I → ℕ) (p q : ℕ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 < envelope d e p q x y := by
  exact mul_pos (by positivity) (Finset.prod_pos fun _ _ => (pow_pos hx _).trans_le (le_max_left ..))

variable {d e : I → ℕ} {p q a b : ℕ}

theorem Below.bound (h : Below d e p q a b) :
    ∃ N : ℕ, 0 < N ∧ ∀ x y : ℝ, 1 ≤ x → 1 ≤ y →
      x*y*(x^a*y^b)^N ≤ (envelope d e p q x y)^N := by
  obtain ⟨N,c,hN,hc,h₁,h₂⟩ := h
  refine ⟨N,hN,fun x y hx hy => ?_⟩
  have ht (i : I) : x^(d i*c i) * y^(e i*(N-c i)) ≤ max (x^d i) (y^e i)^N := by
    rw [pow_mul,pow_mul]
    calc
      _ ≤ max (x^d i) (y^e i)^(c i) * max (x^d i) (y^e i)^(N-c i) := by
        apply mul_le_mul
        · exact pow_le_pow_left₀ (by positivity) (le_max_left ..) _
        · exact pow_le_pow_left₀ (by positivity) (le_max_right ..) _
        · positivity
        positivity
      _ = _ := by rw [← pow_add,Nat.add_sub_of_le (hc i)]
  have hg : (∏ i, x^(d i*c i) * y^(e i*(N-c i))) ≤ (∏ i, max (x^d i) (y^e i))^N := by
    rw [← Finset.prod_pow]
    exact Finset.prod_le_prod (fun _ _ => by positivity) (fun i _ => ht i)
  calc
    _ = x^(a*N+1)*y^(b*N+1) := by rw [mul_pow,pow_succ,pow_succ,pow_mul,pow_mul]; ring
    _ ≤ x^(p*N + ∑ i, d i*c i) * y^(q*N + ∑ i, e i*(N-c i)) :=
      mul_le_mul (pow_le_pow_right₀ hx h₁) (pow_le_pow_right₀ hy h₂) (by positivity) (by positivity)
    _ = (x^p*y^q)^N * ∏ i, x^(d i*c i) * y^(e i*(N-c i)) := by
      rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,Finset.prod_pow_eq_pow_sum,
        pow_add,pow_add,pow_mul,pow_mul,mul_pow]
      ring
    _ ≤ _ := by rw [envelope,mul_pow (x^p*y^q)]; exact mul_le_mul_of_nonneg_left hg (by positivity)

/-- At a pair including a principal value, the gain for a strictly
interior monomial dominates every polynomial in the discriminant. -/
theorem Below.small (h : Below d e p q a b) (A : ℝ) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ x y : ℝ, 1 ≤ x → 1 ≤ y → ‖modulus n‖ ≤ x*y →
      A*(n:ℝ)^k * (x^a*y^b) < envelope d e p q x y := by
  obtain ⟨N,_,hN⟩ := h.bound
  filter_upwards [principal_large 768 (A^N) (k*N)] with n hn x y hx hy hxy
  apply lt_of_pow_lt_pow_left₀ N (envelope_pos d e p q (by linarith) (by linarith)).le
  rw [mul_pow,mul_pow,← pow_mul]
  exact (mul_lt_mul_of_pos_right (hn.trans_le hxy) (by positivity)).trans_le (hN x y hx hy)

end
end ZilberPink.Legendre.CuspBranches
