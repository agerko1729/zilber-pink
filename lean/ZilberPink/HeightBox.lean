import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Int.Interval
import Mathlib.RingTheory.Localization.Integral

/-!
# Finiteness of algebraic coefficients and forms with bounded presentations

A scalar is specified by a nonzero integer polynomial with bounded
degree and coefficient size, together with a choice of root. This
elementary counting argument needs no comparison with Weil heights.
Relating the bounds to arithmetic size estimates and obtaining
injective Chow coordinates are separate inputs.
-/

namespace ZilberPink.HeightBox

/-- A finite set of coefficient positions and a finite set of values
suffice if the recorded coefficients separate the objects. -/
theorem finite_of_coeff {X A B : Type*} (S : Set X) (T : Set A) (U : Set B)
    (ht : T.Finite) (hu : U.Finite) (coeff : X → A → B)
    (lands : ∀ x ∈ S, ∀ i ∈ T, coeff x i ∈ U)
    (separate : ∀ x ∈ S, ∀ y ∈ S, (∀ i ∈ T, coeff x i = coeff y i) → x = y) :
    S.Finite := by
  letI := ht.fintype
  letI := hu.fintype
  let encode : S → (T → U) := fun x i => ⟨coeff x i, lands x.1 x.2 i.1 i.2⟩
  apply Set.finite_coe_iff.mp
  apply Finite.of_injective encode
  intro x y he
  apply Subtype.ext
  exact separate x.1 x.2 y.1 y.2 (fun i hi => congrArg Subtype.val (congrFun he ⟨i, hi⟩))

/-- Nonzero integral equations of bounded degree and coefficient size. -/
def equations (k : ℕ) : Set (Polynomial ℤ) :=
  {p | p ≠ 0 ∧ p.natDegree ≤ k ∧ ∀ i, (p.coeff i).natAbs ≤ 2 ^ k}

/-- The finite set of possible complex coefficients. -/
def scalars (k : ℕ) : Set ℂ :=
  {x | ∃ p ∈ equations k, Polynomial.aeval x p = 0}

/-- Multivariate polynomials in the given variables with bounded
total degree and all coefficients in the scalar set. -/
def forms (I : Type) (k : ℕ) : Set (MvPolynomial I ℂ) :=
  {f | f.totalDegree ≤ k ∧ ∀ d, f.coeff d ∈ scalars k}

theorem equations_finite (k : ℕ) : (equations k).Finite := by
  let b : ℤ := (2 ^ k : ℕ)
  apply finite_of_coeff (equations k) (Set.Iic k) (Set.Icc (-b) b)
    (Set.finite_Iic _) (Set.finite_Icc _ _) Polynomial.coeff
  · intro p hp i _
    have hi := hp.2.2 i
    change -b ≤ p.coeff i ∧ p.coeff i ≤ b
    dsimp only [b]
    omega
  · intro p hp q hq he
    apply Polynomial.ext
    intro i
    by_cases hi : i ≤ k
    · exact he i hi
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hp.2.1.trans_lt (lt_of_not_ge hi)),
        Polynomial.coeff_eq_zero_of_natDegree_lt (hq.2.1.trans_lt (lt_of_not_ge hi))]

theorem scalars_finite (k : ℕ) : (scalars k).Finite := by
  let R := fun p : Polynomial ℤ => {x : ℂ | (p.map (algebraMap ℤ ℂ)).IsRoot x}
  have hf : (⋃ p ∈ equations k, R p).Finite := by
    apply (equations_finite k).biUnion
    intro p hp
    apply Polynomial.finite_setOf_isRoot
    exact (Polynomial.map_ne_zero_iff Int.cast_injective).mpr hp.1
  apply hf.subset
  rintro x ⟨p, hp, he⟩
  refine Set.mem_iUnion₂.mpr ⟨p, hp, ?_⟩
  change (p.map (algebraMap ℤ ℂ)).eval x = 0
  rwa [Polynomial.eval_map, ← Polynomial.aeval_def]

/-- A finite superset of the possible monomials, obtained by bounding
each variable's exponent separately. -/
def exponents (I : Type) (k : ℕ) : Set (I →₀ ℕ) := {d | ∀ i, d i ≤ k}

theorem exponents_finite (I : Type) [Fintype I] (k : ℕ) : (exponents I k).Finite := by
  apply finite_of_coeff (exponents I k) Set.univ (Set.Iic k)
    Set.finite_univ (Set.finite_Iic _) (fun d i => d i)
  · exact fun _ hd i _ => hd i
  · intro x _ y _ he
    exact Finsupp.ext (fun i => he i (Set.mem_univ i))

theorem coeff_zero_outside {I : Type} {k : ℕ} {f : MvPolynomial I ℂ}
    (hf : f.totalDegree ≤ k) {d : I →₀ ℕ} (hd : d ∉ exponents I k) : f.coeff d = 0 := by
  apply MvPolynomial.notMem_support_iff.mp
  intro h
  apply hd
  intro i
  exact (MvPolynomial.monomial_le_degreeOf i h).trans
    ((MvPolynomial.degreeOf_le_totalDegree f i).trans hf)

theorem forms_finite (I : Type) [Fintype I] (k : ℕ) : (forms I k).Finite := by
  apply finite_of_coeff (forms I k) (exponents I k) (scalars k)
    (exponents_finite I k) (scalars_finite k) (fun f d => f.coeff d)
  · exact fun _ hf d _ => hf.2 d
  · intro f hf g hg he
    apply MvPolynomial.ext
    intro d
    by_cases hd : d ∈ exponents I k
    · exact he d hd
    · rw [coeff_zero_outside hf.1 hd, coeff_zero_outside hg.1 hd]


theorem equations_mono : Monotone equations := by
  intro k l h p hp
  exact ⟨hp.1, hp.2.1.trans h, fun i => (hp.2.2 i).trans (Nat.pow_le_pow_right (by decide) h)⟩

theorem scalars_mono : Monotone scalars := by
  rintro k l h x ⟨p, hp, hx⟩
  exact ⟨p, equations_mono h hp, hx⟩

theorem forms_mono (I : Type) : Monotone (forms I) := by
  rintro k l h f ⟨hd, hc⟩
  exact ⟨hd.trans h, fun d => scalars_mono h (hc d)⟩

/-- Clearing rational denominators and bounding the finitely many
coefficients shows that the scalar sets exhaust the algebraic numbers. -/
theorem exists_scalars_iff (x : ℂ) : (∃ k, x ∈ scalars k) ↔ IsAlgebraic ℚ x := by
  rw [← IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ]
  constructor
  · rintro ⟨_, p, hp, he⟩
    exact ⟨p, hp.1, he⟩
  · rintro ⟨p, hp, he⟩
    let size := fun i => (p.coeff i).natAbs
    let k := max p.natDegree (p.support.sup size)
    refine ⟨k, p, ⟨hp, le_max_left _ _, ?_⟩, he⟩
    intro i
    by_cases hi : p.coeff i = 0
    · simp [hi]
    · have hs : size i ≤ p.support.sup size := Finset.le_sup (Polynomial.mem_support_iff.mpr hi)
      exact (hs.trans (le_max_right _ _)).trans k.lt_two_pow_self.le

/-- A form lies in some finite set of bounded presentations exactly
when it has algebraic coefficients. -/
theorem exists_forms_iff {I : Type} (f : MvPolynomial I ℂ) :
    (∃ k, f ∈ forms I k) ↔ ∀ d, IsAlgebraic ℚ (f.coeff d) := by
  constructor
  · rintro ⟨k, _, hc⟩ d
    exact (exists_scalars_iff _).mp ⟨k, hc d⟩
  · intro ha
    choose n hn using fun d => (exists_scalars_iff _).mpr (ha d)
    obtain ⟨n₀, hz⟩ := (exists_scalars_iff 0).mpr isAlgebraic_zero
    let k := max f.totalDegree (max n₀ (f.support.sup n))
    refine ⟨k, le_max_left _ _, fun d => ?_⟩
    by_cases hd : d ∈ f.support
    · have hle : n d ≤ f.support.sup n := Finset.le_sup hd
      exact scalars_mono (by dsimp only [k]; omega : n d ≤ k) (hn d)
    · rw [MvPolynomial.notMem_support_iff.mp hd]
      exact scalars_mono (by dsimp only [k]; omega : n₀ ≤ k) hz

end ZilberPink.HeightBox
