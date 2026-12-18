import ZilberPink.DefinedOverAlgebraics

/-!
# A single equation tested on all scalar multiples

The coefficients of the restriction of a polynomial to a line
through the origin are the values of its homogeneous components.
Thus we can combine finitely many homogeneous equations by raising
each positive-degree form to a power whose degree exceeds all the
previous degrees. The resulting polynomial need not be homogeneous.
-/

namespace ZilberPink.Chow

open MvPolynomial

variable {I : Type} {f : MvPolynomial I ℂ} {d : ℕ}

theorem eval_smul_of_homogeneous (hf : f.IsHomogeneous d) (v : I → ℂ) (c : ℂ) :
    eval (c • v) f = c ^ d * eval v f := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← hf.degree_eq_sum_deg_support he]
  exact mul_left_comm _ _ _

/-- Vanishing along each scalar multiple detects every degree separately. -/
theorem line_eq_zero_iff (P : MvPolynomial I ℂ) (v : I → ℂ) :
    (∀ c : ℂ, eval (c • v) P = 0) ↔ ∀ i, eval v (homogeneousComponent i P) = 0 := by
  let R := Finset.range (P.totalDegree + 1)
  let q := ∑ i ∈ R, Polynomial.monomial i (eval v (homogeneousComponent i P))
  have he (c : ℂ) : q.eval c = eval (c • v) P := by
    have hs : (∑ i ∈ R, homogeneousComponent i P) = P := sum_homogeneousComponent P
    calc
      q.eval c = ∑ i ∈ R, eval (c • v) (homogeneousComponent i P) := by
        rw [show q = _ from rfl, Polynomial.eval_finsetSum]
        apply Finset.sum_congr rfl
        intro i _
        rw [Polynomial.eval_monomial, eval_smul_of_homogeneous (homogeneousComponent_isHomogeneous i P),
          mul_comm]
      _ = eval (c • v) P := by rw [← map_sum, hs]
  constructor
  · intro h i
    have hz : q = 0 := Polynomial.funext (fun c => by rw [he, h, Polynomial.eval_zero])
    by_cases hi : i ∈ R
    · have hc := congrArg (fun p : Polynomial ℂ => p.coeff i) hz
      simpa only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
        Finset.sum_ite_eq', if_pos hi, Polynomial.coeff_zero] using hc
    · have ht : P.totalDegree < i := by simpa [R] using hi
      rw [homogeneousComponent_eq_zero i P ht, map_zero]
  · intro h c
    have hz : q = 0 := by simp only [q, h, map_zero, Finset.sum_const_zero]
    rw [← he, hz, Polynomial.eval_zero]

/-- The common zeros of a finite family of homogeneous equations
over the algebraic numbers are detected by a single polynomial over
the same field, tested on the whole line through each vector. -/
theorem exists_line_equation (F : Finset (MvPolynomial I ℂ))
    (ha : ∀ f ∈ F, ∀ e, IsAlgebraic ℚ (f.coeff e))
    (hh : ∀ f ∈ F, ∃ d : ℕ, f.IsHomogeneous d) :
    ∃ P : MvPolynomial I ℂ, (∀ e, IsAlgebraic ℚ (P.coeff e)) ∧
      ∀ v : I → ℂ, (∀ f ∈ F, eval v f = 0) ↔ (∀ c : ℂ, eval (c • v) P = 0) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    refine ⟨0, ?_, by simp⟩
    simpa only [map_zero] using algebraic_map (0 : MvPolynomial I (algebraicClosure ℚ ℂ))
  | @insert f F _ ih =>
    obtain ⟨P, hP, htest⟩ := ih (fun g hg => ha g (Finset.mem_insert_of_mem hg))
      (fun g hg => hh g (Finset.mem_insert_of_mem hg))
    have haf := ha f (Finset.mem_insert_self ..)
    obtain ⟨d, hf⟩ := hh f (Finset.mem_insert_self ..)
    simp only [Finset.forall_mem_insert, htest]
    by_cases hd : d = 0
    · have hc (v : I → ℂ) : eval v f = eval 0 f := by
        simpa only [hd, pow_zero, zero_smul, one_mul] using (eval_smul_of_homogeneous hf v 0).symm
      by_cases hz : eval 0 f = 0
      · exact ⟨P, hP, fun v => by rw [hc, hz]; simp⟩
      · refine ⟨f, haf, fun v => ?_⟩
        constructor
        · exact fun h => (hz ((hc v).symm.trans h.1)).elim
        · exact fun h => (hz ((hc (0 • v)).symm.trans (h 0))).elim
    let k := P.totalDegree + 1
    have hk : k ≠ 0 := Nat.succ_ne_zero _
    have ht : P.totalDegree < d * k :=
      lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_mul_of_pos_left k (Nat.pos_of_ne_zero hd))
    refine ⟨P + f ^ k, ?_, ?_⟩
    · obtain ⟨g, hg⟩ := exists_algebraic_lift haf
      obtain ⟨p, hp⟩ := exists_algebraic_lift hP
      simpa only [map_add, map_pow, hg, hp] using algebraic_map (p + g ^ k)
    · intro v
      have hz (h : eval v f = 0) (c : ℂ) : eval (c • v) (P + f ^ k) = eval (c • v) P := by
        rw [map_add, map_pow, eval_smul_of_homogeneous hf, h, mul_zero, zero_pow hk, add_zero]
      constructor
      · exact fun h c => (hz h.1 c).trans (h.2 c)
      · intro h
        have hs := (line_eq_zero_iff (P + f ^ k) v).mp h (d * k)
        have hp : homogeneousComponent (d * k) (f ^ k) = f ^ k := by
          rw [homogeneousComponent_of_mem (hf.pow k), if_pos rfl]
        rw [map_add, homogeneousComponent_eq_zero _ _ ht, hp, zero_add, map_pow] at hs
        have he : eval v f = 0 := (pow_eq_zero_iff hk).mp hs
        exact ⟨he, fun c => (hz he c).symm.trans (h c)⟩

end ZilberPink.Chow
