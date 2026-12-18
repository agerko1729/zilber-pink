import Mathlib.Algebra.Group.Submonoid.Membership
import Mathlib.Algebra.Algebra.Prod
import Mathlib.Data.Int.ModEq
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Short words and injectivity in §3.3

The alphabet includes inverse generators. No semisimplicity is needed to
identify trace functions. The degree bound is the dimension of the product
of two matrix algebras.
-/

namespace ZilberPink.Energy

section Algebra

variable (k : Type*) [Field k] {G A : Type*} [Monoid G] [Ring A] [Algebra k A]
variable (ρ : G →* A) (S : Set G)

/-- Span of the values of all words of length at most `n`, including the empty word. -/
def wordSpan (n : ℕ) : Submodule k A :=
  Submodule.span k {z | ∃ w : List G, (∀ y ∈ w, y ∈ S) ∧ w.length ≤ n ∧ ρ w.prod = z}

theorem wordSpan_mono : Monotone (wordSpan k ρ S) := by
  intro n m h
  apply Submodule.span_mono
  rintro z ⟨w, hw, hl, hz⟩
  exact ⟨w, hw, hl.trans h, hz⟩

theorem letter_mul_mem {g : G} (hg : g ∈ S) {n : ℕ} {z : A} (hz : z ∈ wordSpan k ρ S n) :
    ρ g * z ∈ wordSpan k ρ S (n + 1) := by
  unfold wordSpan at hz
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, hl, rfl⟩ := hx
    apply Submodule.subset_span
    refine ⟨g :: w, ?_, Nat.succ_le_succ hl, by simp⟩
    simpa using And.intro hg hw
  | zero => simp
  | add x y hx hy ihx ihy =>
    rw [mul_add]
    exact (wordSpan k ρ S _).add_mem ihx ihy
  | smul r x hx ih =>
    rw [mul_smul_comm]
    exact (wordSpan k ρ S _).smul_mem r ih

/-- One equality in the filtration makes the span stable under every
generator, and hence it contains the value of every word. -/
theorem mem_of_wordSpan_stationary {n : ℕ}
    (he : wordSpan k ρ S n = wordSpan k ρ S (n + 1))
    (w : List G) (hw : ∀ y ∈ w, y ∈ S) :
    ρ w.prod ∈ wordSpan k ρ S n := by
  induction w with
  | nil => exact Submodule.subset_span ⟨[], by simp, Nat.zero_le n, rfl⟩
  | cons g w ih =>
    have hg : g ∈ S := hw g (by simp)
    have ht : ∀ y ∈ w, y ∈ S := fun y hy => hw y (by simp [hy])
    rw [List.prod_cons, map_mul, he]
    exact letter_mul_mem k ρ S hg (ih ht)

variable [FiniteDimensional k A]

/-- Some consecutive spans up to the ambient dimension are equal. -/
theorem exists_stationary :
    ∃ n ≤ Module.finrank k A, wordSpan k ρ S n = wordSpan k ρ S (n + 1) := by
  by_contra! hn
  have h (i : ℕ) (hi : i ≤ Module.finrank k A + 1) :
      i ≤ Module.finrank k (wordSpan k ρ S i) := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have hle := wordSpan_mono k ρ S (Nat.le_succ i)
      have hlt := lt_of_le_of_ne hle (hn i (by omega))
      exact Nat.succ_le_of_lt
        ((ih (by omega)).trans_lt (Submodule.finrank_lt_finrank_of_lt hlt))
  exact Nat.not_succ_le_self _ ((h _ le_rfl).trans (Submodule.finrank_le _))

theorem mem_wordSpan_finrank (hgen : Submonoid.closure S = ⊤) (g : G) :
    ρ g ∈ wordSpan k ρ S (Module.finrank k A) := by
  have hg : g ∈ Submonoid.closure S := by simp [hgen]
  obtain ⟨w, hw, rfl⟩ := Submonoid.exists_list_of_mem_closure hg
  obtain ⟨n, hn, he⟩ := exists_stationary k ρ S
  exact wordSpan_mono k ρ S hn (mem_of_wordSpan_stationary k ρ S he w hw)

end Algebra

variable {G k : Type*} [Monoid G] [Field k] {r : ℕ}
variable (ρ σ : G →* Matrix (Fin r) (Fin r) k) {S : Set G}

/-- Short words in one common alphabet distinguish matrix characters. -/
theorem trace_eq_of_short (hgen : Submonoid.closure S = ⊤)
    (ht : ∀ w : List G, (∀ y ∈ w, y ∈ S) → w.length ≤ 2 * r ^ 2 →
      Matrix.trace (ρ w.prod) = Matrix.trace (σ w.prod)) (g : G) :
    Matrix.trace (ρ g) = Matrix.trace (σ g) := by
  let A := Matrix (Fin r) (Fin r) k
  let τ : G →* A × A := ρ.prod σ
  have hd : Module.finrank k (A × A) = 2 * r ^ 2 := by
    unfold A
    rw [Module.finrank_prod, Module.finrank_matrix]
    simp only [Fintype.card_fin, Module.finrank_self, mul_one]
    ring
  have h (z : A × A) (hz : z ∈ wordSpan k τ S (2 * r ^ 2)) :
      Matrix.trace z.1 = Matrix.trace z.2 := by
    unfold wordSpan at hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨w, hw, hl, rfl⟩ := hx
      exact ht w hw hl
    | zero => rfl
    | add x y hx hy ihx ihy =>
      change Matrix.trace (x.1 + y.1) = Matrix.trace (x.2 + y.2)
      rw [Matrix.trace_add, Matrix.trace_add, ihx, ihy]
    | smul t x hx ih =>
      change Matrix.trace (t • x.1) = Matrix.trace (t • x.2)
      rw [Matrix.trace_smul, Matrix.trace_smul, ih]
  apply h (τ g)
  rw [← hd]
  exact mem_wordSpan_finrank k τ S hgen g

/-- Two integral traces strictly inside the half-modulus interval coincide
when they are congruent. -/
theorem eq_of_small_modEq {a b M : ℤ} (he : Int.ModEq M a b)
    (ha : 2 * |a| < M) (hb : 2 * |b| < M) : a = b := by
  have h : |b - a| < M := (abs_sub b a).trans_lt (by omega)
  exact (sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd he.dvd h)).symm

/-- Convert the short-word logarithmic estimate to the half-modulus bound. -/
theorem small_of_log {a : ℤ} {m : ℕ}
    (ha : Real.log (1 + |(a : ℝ)|) < ((m : ℝ) - 1) * Real.log 2) :
    2 * |a| < (2 : ℤ) ^ m := by
  have h : 2 * (1 + |(a : ℝ)|) < (2 : ℝ) ^ m := by
    apply (Real.log_lt_log_iff (by positivity) (by positivity)).1
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    linarith
  have h' : 2 * |(a : ℝ)| < (2 : ℝ) ^ m := by linarith
  exact_mod_cast h'

/-- The low-energy injection argument, conditional on the logarithmic
short-word trace estimates. The alphabet is common to both branches. -/
theorem trace_eq_of_small_congruent [CharZero k] {m : ℕ}
    (hgen : Submonoid.closure S = ⊤)
    (a b : G → ℤ)
    (ha : ∀ g, Matrix.trace (ρ g) = (a g : k))
    (hb : ∀ g, Matrix.trace (σ g) = (b g : k))
    (he : ∀ g, Int.ModEq (2 ^ m) (a g) (b g))
    (hsize : ∀ w : List G, (∀ y ∈ w, y ∈ S) → w.length ≤ 2 * r ^ 2 →
      Real.log (1 + |(a w.prod : ℝ)|) < ((m : ℝ) - 1) * Real.log 2 ∧
      Real.log (1 + |(b w.prod : ℝ)|) < ((m : ℝ) - 1) * Real.log 2) :
    a = b := by
  have hshort (w : List G) (hw : ∀ y ∈ w, y ∈ S) (hl : w.length ≤ 2 * r ^ 2) :
      Matrix.trace (ρ w.prod) = Matrix.trace (σ w.prod) := by
    obtain ⟨h₁, h₂⟩ := hsize w hw hl
    rw [ha, hb, eq_of_small_modEq (he _) (small_of_log h₁) (small_of_log h₂)]
  funext g
  apply Int.cast_injective (α := k)
  rw [← ha, ← hb]
  exact trace_eq_of_short ρ σ hgen hshort g

/-- Sufficient multiplier for the precision condition if the short-word
bound has multiplier `C`. It absorbs the lost bit in the half-modulus test. -/
noncomputable def traceMultiplier (C : ℝ) : ℝ := (15 * C + Real.log 2) / Real.log 2

theorem trace_threshold {m : ℕ} {C h T A : ℝ}
    (hC : 0 ≤ C) (hh : 1 ≤ h) (hT : 1 ≤ T) (hA : 1 ≤ A)
    (hm : traceMultiplier C * h * T * Real.sqrt A < m) :
    C * h * (1 + 4 * T) * (1 + Real.sqrt (2 * A)) < ((m : ℝ) - 1) * Real.log 2 := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hr : 1 ≤ Real.sqrt A := by simpa using Real.sqrt_le_sqrt hA
  have he : 1 + Real.sqrt (2 * A) ≤ 3 * Real.sqrt A := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hs : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    nlinarith
  have hprod : 1 ≤ h * T * Real.sqrt A := by
    calc
      (1 : ℝ) = 1 * 1 * 1 := by norm_num
      _ ≤ h * T * Real.sqrt A := by gcongr
  have hm' : (15 * C + Real.log 2) * (h * T * Real.sqrt A) < m * Real.log 2 := by
    apply (div_lt_iff₀ hl).1
    unfold traceMultiplier at hm
    convert hm using 1
    ring
  calc
    _ ≤ C * h * (5 * T) * (3 * Real.sqrt A) := by gcongr; linarith
    _ < _ := by linarith [mul_le_mul_of_nonneg_left hprod hl.le]

/-- Over a fixed parameter, branches with a common reduced character and
energy at most `2A` form a subsingleton. Distinct branches must represent
distinct characters. The analytic input is the short-word trace bound
in a common alphabet, after substituting the height estimate. -/
theorem low_energy_unique [CharZero k] {F : Type*} {m : ℕ} {C h T A : ℝ}
    (hgen : Submonoid.closure S = ⊤)
    (rep : F → G →* Matrix (Fin r) (Fin r) k) (tr : F → G → ℤ) (e : F → ℝ)
    (htr : ∀ u g, Matrix.trace (rep u g) = (tr u g : k))
    (hinj : Function.Injective tr)
    (hmod : ∀ u v g, Int.ModEq (2 ^ m) (tr u g) (tr v g))
    (hC : 0 ≤ C) (hh : 1 ≤ h) (hT : 1 ≤ T) (hA : 1 ≤ A)
    (hm : traceMultiplier C * h * T * Real.sqrt A < m)
    (hsize : ∀ u (w : List G), (∀ y ∈ w, y ∈ S) → w.length ≤ 2 * r ^ 2 →
      Real.log (1 + |(tr u w.prod : ℝ)|) ≤
        C * h * (1 + 4 * T) * (1 + Real.sqrt (e u))) :
    Set.Subsingleton {u | e u ≤ 2 * A} := by
  have hb (u : F) (hu : e u ≤ 2 * A) (w : List G)
      (hw : ∀ y ∈ w, y ∈ S) (hl : w.length ≤ 2 * r ^ 2) :
      Real.log (1 + |(tr u w.prod : ℝ)|) < ((m : ℝ) - 1) * Real.log 2 := by
    calc
      _ ≤ _ := hsize u w hw hl
      _ ≤ C * h * (1 + 4 * T) * (1 + Real.sqrt (2 * A)) := by gcongr
      _ < _ := trace_threshold hC hh hT hA hm
  intro u hu v hv
  apply hinj
  exact trace_eq_of_small_congruent (rep u) (rep v) hgen (tr u) (tr v)
    (htr u) (htr v) (hmod u v) (fun w hw hl => ⟨hb u hu w hw hl, hb v hv w hw hl⟩)

end ZilberPink.Energy
