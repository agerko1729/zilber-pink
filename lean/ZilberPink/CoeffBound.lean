import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.Matrix.MvPolynomial
import Mathlib.Analysis.Complex.Basic

/-!
# Bounds on coefficients of integral polynomial products

A polynomial has bound `b` if multiplying by it increases
the maximum absolute coefficient by a factor of at most
`b`. This bound composes directly under products, and also
bounds each coefficient by testing on the constant one.
-/

namespace ZilberPink

open MvPolynomial

variable {I : Type}

structure CoeffBound (p : MvPolynomial I ℤ) (b : ℝ) : Prop where
  nonneg : 0 ≤ b
  bound : ∀ (q : MvPolynomial I ℤ) (t : ℝ), 0 ≤ t → (∀ e, ‖((q.coeff e : ℤ) : ℂ)‖ ≤ t) →
    ∀ e, ‖(((p * q).coeff e : ℤ) : ℂ)‖ ≤ b * t

namespace CoeffBound

variable {p q : MvPolynomial I ℤ} {b c : ℝ}

theorem coeff (h : CoeffBound p b) (e : I →₀ ℕ) : ‖((p.coeff e : ℤ) : ℂ)‖ ≤ b := by
  classical
  have h₁ (e : I →₀ ℕ) : ‖(((1 : MvPolynomial I ℤ).coeff e : ℤ) : ℂ)‖ ≤ 1 := by
    rw [coeff_one]
    split <;> simp
  simpa only [mul_one] using h.bound 1 1 zero_le_one h₁ e

theorem mono (h : CoeffBound p b) (hc : b ≤ c) : CoeffBound p c :=
  ⟨h.nonneg.trans hc, fun q t ht hq e => (h.bound q t ht hq e).trans (mul_le_mul_of_nonneg_right hc ht)⟩

theorem zero (hb : 0 ≤ b) : CoeffBound (0 : MvPolynomial I ℤ) b :=
  ⟨hb, fun _ _ ht _ _ => by simp only [zero_mul, coeff_zero, Int.cast_zero, norm_zero]; exact mul_nonneg hb ht⟩

theorem one : CoeffBound (1 : MvPolynomial I ℤ) 1 := by
  refine ⟨zero_le_one, fun _ _ _ h e => ?_⟩
  simpa only [one_mul] using h e

theorem const {a : ℤ} (h : ‖(a : ℂ)‖ ≤ b) : CoeffBound (C a : MvPolynomial I ℤ) b := by
  have hb := (norm_nonneg _).trans h
  refine ⟨hb, fun _ _ _ hq e => ?_⟩
  rw [coeff_C_mul, Int.cast_mul, norm_mul]
  exact mul_le_mul h (hq e) (norm_nonneg _) hb

theorem var (i : I) : CoeffBound (X i : MvPolynomial I ℤ) 1 := by
  classical
  refine ⟨zero_le_one, fun q _ ht hq e => ?_⟩
  rw [one_mul, coeff_X_mul']
  split
  · exact hq _
  · simpa using ht

theorem neg (h : CoeffBound p b) : CoeffBound (-p) b := by
  refine ⟨h.nonneg, fun q t ht hq e => ?_⟩
  simpa only [neg_mul, coeff_neg, Int.cast_neg, norm_neg] using h.bound q t ht hq e

theorem add (hp : CoeffBound p b) (hq : CoeffBound q c) : CoeffBound (p + q) (b + c) := by
  refine ⟨add_nonneg hp.nonneg hq.nonneg, fun s t ht hs e => ?_⟩
  rw [add_mul, coeff_add, Int.cast_add, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hp.bound s t ht hs e) (hq.bound s t ht hs e))

theorem mul (hp : CoeffBound p b) (hq : CoeffBound q c) : CoeffBound (p * q) (b * c) := by
  refine ⟨mul_nonneg hp.nonneg hq.nonneg, fun s t ht hs e => ?_⟩
  rw [mul_assoc, mul_assoc]
  exact hp.bound _ _ (mul_nonneg hq.nonneg ht) (hq.bound s t ht hs) e

variable {J : Type} [Fintype J] {f : J → MvPolynomial I ℤ}

theorem sum (h : ∀ i, CoeffBound (f i) b) :
    CoeffBound (∑ i, f i) (Fintype.card J * b) := by
  classical
  suffices ∀ s : Finset J, CoeffBound (∑ i ∈ s, f i) (∑ _ ∈ s, b) by
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero (I := I) (le_refl (0 : ℝ))
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

theorem prod (h : ∀ i, CoeffBound (f i) b) :
    CoeffBound (∏ i, f i) (b ^ Fintype.card J) := by
  classical
  suffices ∀ s : Finset J, CoeffBound (∏ i ∈ s, f i) (∏ _ ∈ s, b) by
    simpa only [Finset.prod_const, Finset.card_univ] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using one (I := I)
  | insert i s hi ih => simpa only [Finset.prod_insert hi] using (h i).mul ih

theorem det {n : ℕ} {A : Matrix (Fin n) (Fin n) (MvPolynomial I ℤ)}
    (h : ∀ i j, CoeffBound (A i j) b) :
    CoeffBound A.det (n.factorial * b ^ n) := by
  rw [Matrix.det_apply]
  have he (σ : Equiv.Perm (Fin n)) :
      CoeffBound (Equiv.Perm.sign σ • ∏ i, A (σ i) i) (b ^ n) := by
    have hp : CoeffBound (∏ i, A (σ i) i) (b ^ n) := by
      simpa only [Fintype.card_fin] using prod fun i => h (σ i) i
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
    · simpa [hs] using hp
    · simpa [hs, Units.smul_def] using hp.neg
  simpa only [Fintype.card_perm, Fintype.card_fin] using sum he

end CoeffBound
end ZilberPink
