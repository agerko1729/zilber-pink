import ZilberPink.QTScale
import ZilberPink.QTTest

/-!
# The cost of evaluating an affine test at an algebraic point

Use the compositum with the field of one test at a time.
The denominator and the sizes of all conjugates of the
coordinates may grow exponentially in a polynomial budget.
-/

namespace ZilberPink.Sampling

open Precision Separation MvPolynomial Filter

variable {n k b : ℕ} {x : Fin n → ℂ}

def AlgebraicBudget (x : Fin n → ℂ) (B : ℕ) : Prop :=
  ∃ (K : CoeffField) (_ : NumberField K) (D : ℕ), Module.finrank ℚ K ≤ B ∧ 0 < D ∧ D ≤ 2^B ∧
    ∀ i, Clear K D B (x i)

theorem AlgebraicBudget.value_lower (hx : AlgebraicBudget x (k^b)) (hk : 1 ≤ k) (hn : n ≤ k)
    {p : MvPolynomial (Fin n) ℂ} (hp : p ∈ tests (Fin n) k) (he : eval x p ≠ 0) :
    (2 : ℝ)⁻¹ ^ jetCost n n (b+1) k ≤ ‖eval x p‖ := by
  obtain ⟨L,hL,M,hr,hM,hm,hx⟩ := hx
  letI := hL
  obtain ⟨J,hJ,N,hl,hf,hN,hden,hp'⟩ := clear_test hp L
  letI := hJ
  let B := jetBudget n (b+1) k
  have hk' : k ≤ B := by unfold B jetBudget; omega
  have hb' : k^(b+1) ≤ B := by unfold B jetBudget; omega
  have hb : k^b ≤ B := (Nat.pow_le_pow_right hk (Nat.le_succ _)).trans hb'
  have hdeg := degree_le_of_test hp
  have hcard : p.support.card ≤ (2*k+1)^n := by
    refine (support_card_bound p).trans ?_
    rw [Fintype.card_fin]
    exact Nat.pow_le_pow_left (by omega) _
  have h₁ : Module.finrank ℚ J ≤ B := (hf.trans (Nat.mul_le_mul_right _ hr)).trans (by rwa [← pow_succ])
  have hs : k^2 ≤ (2*k)^2 := Nat.pow_le_pow_left (by omega) _
  have h₂ : N ≤ 2^B := hden.trans (Nat.pow_le_pow_right (by decide)
    ((Nat.mul_le_mul hs hcard).trans (by unfold B jetBudget; omega)))
  have h₃ : ClearPoly J N B p := hp'.mono (hs.trans (by unfold B jetBudget; omega))
  have h₄ : ∀ i, Clear J M B (x i) := fun i => ((hx i).of_le hl).mono hb
  have h₅ : ∀ i : Fin n, ClearPoly J M B ((0 : PolyField n) i) :=
    fun _ e => by simpa using Clear.zero J M B
  have hv := lieIter_lower (A := 0) (v := 0) (hn.trans hk') h₁ hN h₂ hM
    (hm.trans (Nat.pow_le_pow_right (by decide) hb)) h₃ (hdeg.trans hk') h₅
    (by simp) (by simp) h₄ (Nat.zero_le _) he
  exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_left ..)).trans hv

/-- The exponent depends only on the coordinate dimension and the
fixed power in the point budget. -/
theorem algebraic_value_lower (n b : ℕ) :
    ∃ c : ℕ, ∀ᶠ k in atTop, ∀ (x : Fin n → ℂ), AlgebraicBudget x (k^b) →
      ∀ p ∈ tests (Fin n) k, eval x p ≠ 0 → Real.exp (-((k : ℝ)^c)) ≤ ‖eval x p‖ := by
  obtain ⟨c,_,hc⟩ := jetCost_polynomial n n (b+1)
  refine ⟨c,?_⟩
  filter_upwards [hc,eventually_ge_atTop n,eventually_ge_atTop 1] with k hc hn hk x hx p hp he
  refine le_trans ?_ (hx.value_lower hk hn hp he)
  rw [Real.exp_neg,inv_pow]
  apply inv_anti₀ (by positivity)
  rw [← Nat.cast_pow]
  exact (pow_le_pow_right₀ (by norm_num) hc).trans (two_pow_le_exp _)

end ZilberPink.Sampling
