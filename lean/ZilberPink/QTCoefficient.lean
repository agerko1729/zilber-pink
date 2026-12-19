import ZilberPink.QTScale
import ZilberPink.QTTest

/-!
# Lower bound for a nonzero Taylor coefficient

The initial point and the polynomial vector field are algebraic.
For a degree and height budget and any fixed polynomial bound
on the index, every nonzero Taylor coefficient of the restricted
test has negative logarithm bounded by a power of the budget.
-/

namespace ZilberPink.Separation

open MvPolynomial Filter

variable {d n : ℕ} {A : PolyField n} {γ : ℂ → Fin n → ℂ}

private theorem at_scale (h : Follows γ A) (e : Fin d → Fin n) {k b v : ℕ}
    {L : CoeffField} [NumberField L] {M : ℕ} (hM : 0 < M) (hm : M ≤ 2^k)
    (hn : n ≤ k) (hL : Module.finrank ℚ L ≤ k) (hx : ∀ i, Clear L M k (γ 0 i))
    (hA : ∀ i, ClearPoly L M k (A i)) (hD : ∀ i, (A i).totalDegree ≤ k)
    (hS : ∀ i, (A i).support.card ≤ k) {p : MvPolynomial (Fin d) ℂ}
    (hp : p ∈ affineTests d k) (hv : v ≤ k^b)
    (he : iteratedDeriv v (fun t => eval (γ t ∘ e) p) 0 ≠ 0) :
    v.factorial * (2 : ℝ)⁻¹ ^ jetCost n d b k ≤ ‖iteratedDeriv v (fun t => eval (γ t ∘ e) p) 0‖ := by
  rw [h.iterated_projection] at he ⊢
  let B := jetBudget d b k
  have hk : k ≤ B := by unfold B jetBudget; omega
  have hv' : v ≤ B := by unfold B jetBudget; omega
  have ht := affineTests_subset d k hp
  obtain ⟨J,hJ,N,hl,hf,hN,hden,hp'⟩ := clear_test ht L
  letI := hJ
  have hdeg := Precision.degree_le_of_test ht
  have hcard : p.support.card ≤ (2*k+1)^d := by
    refine (Precision.support_card_bound p).trans ?_
    rw [Fintype.card_fin]
    exact Nat.pow_le_pow_left (by omega) _
  have h₁ : Module.finrank ℚ J ≤ B := (hf.trans (Nat.mul_le_mul_right _ hL)).trans (by unfold B jetBudget; omega)
  have h₂ : N ≤ 2^B := by
    apply hden.trans (Nat.pow_le_pow_right (by decide) ?_)
    exact (Nat.mul_le_mul_left _ hcard).trans (by unfold B jetBudget; omega)
  have h₃ : ClearPoly J N B (rename e p) := (hp'.rename e).mono (by unfold B jetBudget; omega)
  have h₄ : (rename e p).totalDegree ≤ B := ((totalDegree_rename_le e p).trans hdeg).trans (by unfold B jetBudget; omega)
  have h₅ : ∀ i, ClearPoly J M B (A i) := fun i j => ((hA i j).of_le hl).mono hk
  have h₆ : ∀ i, Clear J M B (γ 0 i) := fun i => ((hx i).of_le hl).mono hk
  exact factorial_lower hv' (lieIter_lower (hn.trans hk) h₁ hN h₂ hM
    (hm.trans (Nat.pow_le_pow_right (by decide) hk)) h₃ h₄ h₅ (fun i => (hD i).trans hk)
    (fun i => (hS i).trans hk) h₆ hv' he)

theorem Follows.taylor_lower (h : Follows γ A)
    (hA : ∀ i j, IsAlgebraic ℚ ((A i).coeff j)) (hx : ∀ i, IsAlgebraic ℚ (γ 0 i))
    (e : Fin d → Fin n) (b : ℕ) :
    ∃ c : ℕ, b ≤ c ∧ ∀ᶠ k in atTop, ∀ p ∈ affineTests d k, ∀ v ≤ k^b,
      iteratedDeriv v (fun t => eval (γ t ∘ e) p) 0 ≠ 0 →
      v.factorial * (2 : ℝ)⁻¹ ^ (k^c) ≤ ‖iteratedDeriv v (fun t => eval (γ t ∘ e) p) 0‖ := by
  obtain ⟨L,hL,M,H,hM,hm,hx,hA⟩ := clear_vector_field A (γ 0) hA hx
  letI := hL
  obtain ⟨D,hD⟩ := Finite.exists_le (fun i => (A i).totalDegree)
  obtain ⟨S,hS⟩ := Finite.exists_le (fun i => (A i).support.card)
  obtain ⟨c,hc,hcost⟩ := jetCost_polynomial n d b
  refine ⟨c,hc,?_⟩
  filter_upwards [hcost,eventually_ge_atTop n,eventually_ge_atTop (Module.finrank ℚ L),
    eventually_ge_atTop H,eventually_ge_atTop D,eventually_ge_atTop S] with k ht hn hf hh hd hs p hp v hv he
  have h' := at_scale h e hM (hm.trans (Nat.pow_le_pow_right (by decide) hh)) hn hf
    (fun i => (hx i).mono hh) (fun i => (hA i).mono hh) (fun i => (hD i).trans hd)
    (fun i => (hS i).trans hs) hp hv he
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) ht) (by positivity)).trans h'

end ZilberPink.Separation
