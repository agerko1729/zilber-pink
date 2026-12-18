import Mathlib.Data.Set.Card.Arithmetic
import ZilberPink.NorthcottBound

/-!
# Counting bounded polynomials

Integral equations are encoded by their first `k + 1` coefficients.
Each equation contributes at most `k` choices of root. For forms we
use a box of exponents containing every monomial of bounded degree.
These counts bound the number of distinct polynomials of bounded
degree and field degree with individually bounded absolute
coefficient heights, without rescaling the forms.
-/

namespace ZilberPink.HeightBox

theorem ncard_of_coeff {X A B : Type*} (S : Set X) (T : Set A) (U : Set B)
    (ht : T.Finite) (hu : U.Finite) (coeff : X → A → B)
    (lands : ∀ x ∈ S, ∀ i ∈ T, coeff x i ∈ U)
    (separate : ∀ x ∈ S, ∀ y ∈ S, (∀ i ∈ T, coeff x i = coeff y i) → x = y) :
    S.ncard ≤ U.ncard ^ T.ncard := by
  letI := ht.fintype
  letI := hu.fintype
  let encode : S → (T → U) := fun x i => ⟨coeff x i, lands x.1 x.2 i.1 i.2⟩
  have hi : Function.Injective encode := by
    intro x y he
    apply Subtype.ext
    exact separate x.1 x.2 y.1 y.2 (fun i hi => congrArg Subtype.val (congrFun he ⟨i, hi⟩))
  simpa only [Nat.card_fun, Nat.card_coe_set_eq] using Nat.card_le_card_of_injective encode hi

private theorem ncard_Iic (k : ℕ) : (Set.Iic k).ncard = k + 1 := by
  rw [← Finset.coe_Iic, Set.ncard_coe_finset, Nat.card_Iic]

theorem ncard_equations_le (k : ℕ) : (equations k).ncard ≤ 2 ^ ((k + 2) * (k + 1)) := by
  let b : ℤ := (2 ^ k : ℕ)
  have hb : (Set.Icc (-b) b).ncard ≤ 2 ^ (k + 2) := by
    rw [← Finset.coe_Icc, Set.ncard_coe_finset, Int.card_Icc, pow_add]
    have hp : 0 < 2 ^ k := by positivity
    dsimp only [b]
    omega
  have he : (equations k).ncard ≤ (Set.Icc (-b) b).ncard ^ (Set.Iic k).ncard := by
    apply ncard_of_coeff _ _ _ (Set.finite_Iic _) (Set.finite_Icc _ _) Polynomial.coeff
    · intro p hp i _
      have hi := hp.2.2 i
      change -b ≤ p.coeff i ∧ p.coeff i ≤ b
      dsimp only [b]
      omega
    · intro p hp q hq h
      apply Polynomial.ext
      intro i
      by_cases hi : i ≤ k
      · exact h i hi
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hp.2.1.trans_lt (lt_of_not_ge hi)),
          Polynomial.coeff_eq_zero_of_natDegree_lt (hq.2.1.trans_lt (lt_of_not_ge hi))]
  rw [ncard_Iic] at he
  rw [pow_mul]
  exact he.trans (Nat.pow_le_pow_left hb _)

theorem ncard_scalars_le_degree_mul (k : ℕ) :
    (scalars k).ncard ≤ k * 2 ^ ((k + 2) * (k + 1)) := by
  letI := (equations_finite k).fintype
  let R : equations k → Set ℂ := fun p => p.val.rootSet ℂ
  have he : scalars k = ⋃ p, R p := by
    ext x
    constructor
    · rintro ⟨p, hp, hx⟩
      exact Set.mem_iUnion.mpr ⟨⟨p, hp⟩, (Polynomial.mem_rootSet_of_ne hp.1).mpr hx⟩
    · intro hx
      obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hx
      exact ⟨p.val, p.property, Polynomial.aeval_eq_zero_of_mem_rootSet hp⟩
  rw [he]
  calc
    (⋃ p, R p).ncard ≤ ∑ p, (R p).ncard := Set.ncard_iUnion_le_of_fintype R
    _ ≤ ∑ _p : equations k, k := Finset.sum_le_sum fun p _ =>
      (Polynomial.ncard_rootSet_le p.val ℂ).trans p.property.2.1
    _ = k * (equations k).ncard := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id,
        ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, mul_comm]
    _ ≤ k * 2 ^ ((k + 2) * (k + 1)) := Nat.mul_le_mul_left k (ncard_equations_le k)

theorem degree_mul_le_pow_sq (k : ℕ) :
    k * 2 ^ ((k + 2) * (k + 1)) ≤ 2 ^ ((k + 2) ^ 2) := by
  have hk : k ≤ 2 ^ (k + 2) := le_trans (by omega) (k + 2).lt_two_pow_self.le
  calc
    _ ≤ 2 ^ (k + 2) * 2 ^ ((k + 2) * (k + 1)) := Nat.mul_le_mul_right _ hk
    _ = 2 ^ ((k + 2) ^ 2) := by rw [← pow_add]; congr 1; ring

theorem ncard_scalars_le (k : ℕ) : (scalars k).ncard ≤ 2 ^ ((k + 2) ^ 2) :=
  (ncard_scalars_le_degree_mul k).trans (degree_mul_le_pow_sq k)

theorem ncard_exponents_le (I : Type) [Fintype I] (k : ℕ) :
    (exponents I k).ncard ≤ (k + 1) ^ Fintype.card I := by
  have he := ncard_of_coeff (exponents I k) Set.univ (Set.Iic k)
    Set.finite_univ (Set.finite_Iic _) (fun d i => d i)
    (fun _ hd i _ => hd i)
    (fun _ _ _ _ h => Finsupp.ext (fun i => h i (Set.mem_univ i)))
  simpa only [ncard_Iic, Set.ncard_univ, Nat.card_eq_fintype_card] using he

theorem ncard_forms_le (I : Type) [Fintype I] (k : ℕ) :
    (forms I k).ncard ≤ 2 ^ ((k + 2) ^ 2 * (k + 1) ^ Fintype.card I) := by
  have he : (forms I k).ncard ≤ (scalars k).ncard ^ (exponents I k).ncard := by
    apply ncard_of_coeff _ _ _ (exponents_finite I k) (scalars_finite k) (fun f d => f.coeff d)
    · exact fun _ hf d _ => hf.2 d
    · intro f hf g hg h
      apply MvPolynomial.ext
      intro d
      by_cases hd : d ∈ exponents I k
      · exact h d hd
      · rw [coeff_zero_outside hf.1 hd, coeff_zero_outside hg.1 hd]
  rw [pow_mul]
  exact (he.trans (Nat.pow_le_pow_left (ncard_scalars_le k) _)).trans
    (Nat.pow_le_pow_right (by positivity) (ncard_exponents_le I k))

/-- Bound each coefficient by its logarithmic height per field degree in base two.
The polynomial itself belongs to the box in its given normalization. -/
theorem forms_of_logHeight_coeffs {I K : Type} [Field K] [NumberField K] {d h D : ℕ}
    (σ : K →+* ℂ) (q : MvPolynomial I K) (hd : Module.finrank ℚ K ≤ d)
    (hD : q.totalDegree ≤ D)
    (hh : ∀ e, Height.logHeight₁ (q.coeff e) ≤ (h : ℝ) * Module.finrank ℚ K * Real.log 2) :
    q.map σ ∈ forms I (max D (d + (2 * (h * d)) * d)) := by
  classical
  constructor
  · refine le_trans ?_ (hD.trans (le_max_left _ _))
    unfold MvPolynomial.totalDegree
    exact Finset.sup_mono (MvPolynomial.support_map_subset _ _)
  · intro e
    rw [MvPolynomial.coeff_map]
    apply scalars_mono (le_max_right _ _)
    apply mem_scalars_of_height σ hd
    apply (Real.log_le_log_iff (Height.mulHeight₁_pos _) (by positivity)).mp
    rw [Real.log_pow, Nat.cast_mul, ← Height.logHeight₁_eq_log_mulHeight₁]
    refine (hh e).trans ?_
    gcongr

end ZilberPink.HeightBox
