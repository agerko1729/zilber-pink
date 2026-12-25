import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Preorders on a bounded commutative semiring
-/

namespace ZilberPink.Spectrum
variable {S : Type*} [CommSemiring S] (R : S → S → Prop)

/-- Multiplication and addition by any element preserve the preorder.
Each nonzero element lies between one and a natural number. -/
structure Bounded : Prop where
  refl : ∀ a, R a a
  trans : ∀ {a b c}, R a b → R b c → R a c
  add : ∀ {a b}, R a b → ∀ c, R (a+c) (b+c)
  mul : ∀ {a b}, R a b → ∀ c, R (a*c) (b*c)
  zero : ∀ a, R 0 a
  one : ∀ {a}, a ≠ 0 → R 1 a
  bound : ∀ a, ∃ n : ℕ, R a n

structure Stable : Prop extends Bounded R where
  add_cancel : ∀ {a b c}, R (a+c) (b+c) → R a b
  mul_cancel : ∀ {a b c}, R 1 c → R (a*c) (b*c) → R a b

def MonotoneMap (f : S →+* ℝ) : Prop := ∀ a b, R a b → f a ≤ f b

variable {R}

theorem Bounded.add₂ (h : Bounded R) {a b c d : S} (h₁ : R a b) (h₂ : R c d) :
    R (a+c) (b+d) :=
  h.trans (h.add h₁ c) (by rw [add_comm b c, add_comm b d]; exact h.add h₂ b)

theorem Bounded.mul₂ (h : Bounded R) {a b c d : S} (h₁ : R a b) (h₂ : R c d) :
    R (a*c) (b*d) :=
  h.trans (h.mul h₁ c) (by rw [mul_comm b c, mul_comm b d]; exact h.mul h₂ b)

theorem Bounded.add_right (h : Bounded R) (a c : S) : R a (a+c) := by
  simpa only [add_zero] using h.add₂ (h.refl a) (h.zero c)

theorem Bounded.nat (h : Bounded R) {m n : ℕ} (l : m ≤ n) : R m n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le l
  rw [Nat.cast_add]
  exact h.add_right _ _

theorem Stable.nat_le (h : Stable R) (hn : ¬ R 1 0) {m n : ℕ} (l : R m n) : m ≤ n := by
  by_contra! hl
  have hw := h.trans (h.toBounded.nat (show 1 + n ≤ m by omega)) l
  apply hn
  apply h.add_cancel (c := (n:S))
  simpa only [Nat.cast_add, Nat.cast_one, zero_add] using hw

end ZilberPink.Spectrum

/-!
## A real homomorphism from a total preorder

Compare each multiple of an element with the natural numbers.
The lower rational bounds have a supremum. Approximating two
elements at denominator n gives bounds on their sum at denominator
n and on their product at denominator n².
-/

namespace ZilberPink.Spectrum.Stable

variable {S : Type*} [CommSemiring S] {R : S → S → Prop}
variable (h : Stable R) (hn : ¬ R 1 0) (ht : ∀ a b, R a b ∨ R b a)

private def cut (R : S → S → Prop) (a : S) : Set ℝ :=
  {x | ∃ m n : ℕ, 0 < n ∧ R m (a * n) ∧ x = (m : ℝ) / n}

private noncomputable def value (R : S → S → Prop) (a : S) : ℝ := sSup (cut R a)

include h hn in
private theorem upper {a : S} {m n : ℕ} (hp : 0 < n) (hm : R (a * n) m) :
    (m : ℝ) / n ∈ upperBounds (cut R a) := by
  rintro _ ⟨i, j, hj, hi, rfl⟩
  apply (div_le_div_iff₀ (Nat.cast_pos.mpr hj) (Nat.cast_pos.mpr hp)).mpr
  have hb : R (↑(i * n) : S) (↑(m * j) : S) := by
    rw [Nat.cast_mul, Nat.cast_mul]
    apply h.trans (h.mul hi n)
    rw [mul_right_comm]
    exact h.mul hm j
  exact_mod_cast h.nat_le hn hb

include h hn in
private theorem bounds {a : S} {n i j : ℕ} (hp : 0 < n) (hi : R i (a * n)) (hj : R (a * n) j) :
    (i : ℝ) ≤ value R a * n ∧ value R a * n ≤ j := by
  have hu := upper h hn hp hj
  have hl : (i : ℝ) / n ∈ cut R a := ⟨i, n, hp, hi, rfl⟩
  exact ⟨(div_le_iff₀ (Nat.cast_pos.mpr hp)).mp (le_csSup ⟨_, hu⟩ hl),
    (le_div_iff₀ (Nat.cast_pos.mpr hp)).mp (csSup_le ⟨_, hl⟩ hu)⟩

include h hn in
private theorem value_nat (n : ℕ) : value R n = (n : ℝ) := by
  have he : (n : S) * (↑(1 : ℕ) : S) = n := by simp
  have hb := bounds h hn (a := (n : S)) (i := n) (j := n) Nat.zero_lt_one
    (by rw [he]; exact h.refl _) (by rw [he]; exact h.refl _)
  simpa only [Nat.cast_one, mul_one] using le_antisymm hb.2 hb.1

include h hn in
private theorem value_mono {a b : S} (hab : R a b) : value R a ≤ value R b := by
  obtain ⟨m, hm⟩ := h.bound b
  have hu := upper h hn (a := b) (m := m) Nat.zero_lt_one (by simpa using hm)
  apply csSup_le
  · exact ⟨_, 0, 1, Nat.zero_lt_one, by simpa using h.zero a, rfl⟩
  rintro _ ⟨i, j, hj, hi, rfl⟩
  exact le_csSup ⟨_, hu⟩ ⟨i, j, hj, h.trans hi (h.mul hab j), rfl⟩

include h ht in
private theorem between (a : S) : ∃ m : ℕ, R m a ∧ R a (↑(m + 1) : S) := by
  obtain ⟨n, hn⟩ := h.bound a
  induction n with
  | zero => exact ⟨0, by simpa using h.zero a, h.trans hn (h.toBounded.nat (Nat.zero_le 1))⟩
  | succ n ih =>
    rcases ht a n with hl | hl
    · exact ih hl
    exact ⟨n, hl, hn⟩

private theorem close_eq {x y C : ℝ} (hb : ∀ n : ℕ, 0 < n → |x - y| * n ≤ C) : x = y := by
  by_contra he
  have hp : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr he)
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 (C / |x - y|))
  have hl := (div_lt_iff₀ hp).mp ((le_max_right ..).trans_lt hn)
  exact hl.not_ge (by rw [mul_comm]; exact hb n (Nat.cast_pos.mp ((le_max_left ..).trans_lt hn)))

include h hn ht in
private theorem value_add (a b : S) : value R (a + b) = value R a + value R b := by
  apply close_eq (C := 2)
  intro n hp
  obtain ⟨i, hi, hi'⟩ := between h ht (a * n)
  obtain ⟨j, hj, hj'⟩ := between h ht (b * n)
  have ha := bounds h hn hp hi hi'
  have hb := bounds h hn hp hj hj'
  have hl : R (↑(i + j) : S) ((a + b) * n) := by
    rw [Nat.cast_add, add_mul]
    exact h.toBounded.add₂ hi hj
  have hu : R ((a + b) * n) (↑((i + 1) + (j + 1)) : S) := by
    rw [Nat.cast_add, add_mul]
    exact h.toBounded.add₂ hi' hj'
  have hc := bounds h hn hp hl hu
  simp only [Nat.cast_add, Nat.cast_one] at ha hb hc
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), ← abs_mul, abs_le]
  constructor <;> linarith only [ha.1, ha.2, hb.1, hb.2, hc.1, hc.2]

include h hn ht in
private theorem value_mul (a b : S) : value R (a * b) = value R a * value R b := by
  apply close_eq (C := value R a + value R b + 1)
  intro n hp
  obtain ⟨i, hi, hi'⟩ := between h ht (a * n)
  obtain ⟨j, hj, hj'⟩ := between h ht (b * n)
  have ha := bounds h hn hp hi hi'
  have hb := bounds h hn hp hj hj'
  have he : (a * b) * (↑(n * n) : S) = (a * n) * (b * n) := by rw [Nat.cast_mul, mul_mul_mul_comm]
  have hl : R (↑(i * j) : S) ((a * b) * (↑(n * n) : S)) := by
    rw [he, Nat.cast_mul]
    exact h.toBounded.mul₂ hi hj
  have hu : R ((a * b) * (↑(n * n) : S)) (↑((i + 1) * (j + 1)) : S) := by
    rw [he, Nat.cast_mul]
    exact h.toBounded.mul₂ hi' hj'
  have hc := bounds h hn (mul_pos hp hp) hl hu
  have hs := mul_le_mul ha.1 hb.1 (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans ha.1)
  have ht' := mul_le_mul ha.2 hb.2 ((Nat.cast_nonneg _).trans hb.1) (Nat.cast_nonneg _)
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hc ht'
  have h₁ : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hp
  apply (mul_le_mul_iff_left₀ (show (0 : ℝ) < n from Nat.cast_pos.mpr hp)).mp
  rw [mul_assoc, ← abs_of_nonneg (mul_self_nonneg (n : ℝ)), ← abs_mul, abs_le]
  constructor <;> linarith only [hc.1, hc.2, hs, ht', ha.1, hb.1, h₁]

include h hn ht in
theorem real_map : ∃ f : S →+* ℝ, MonotoneMap R f :=
  ⟨{ toFun := value R
     map_zero' := by simpa only [Nat.cast_zero] using value_nat h hn 0
     map_one' := by simpa only [Nat.cast_one] using value_nat h hn 1
     map_add' := value_add h hn ht
     map_mul' := value_mul h hn ht }, fun _ _ hab => value_mono h hn hab⟩

end ZilberPink.Spectrum.Stable
