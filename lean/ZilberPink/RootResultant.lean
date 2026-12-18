import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# Counting common roots with a resultant

Use the resultant of the monic polynomial and the affine combination
`1 + ∑ i, X i * q i`. Its total degree in the independent variables
`X i` counts roots where at least one of the tests fails, with
multiplicity. The constant term of each root factor is one.
-/

namespace ZilberPink.RootElimination

noncomputable section

variable {I : Type*}

/-- The number of roots where at least one equation fails. -/
def badCount (p : Polynomial ℂ) (q : I → Polynomial ℂ) : ℕ := by
  classical
  exact p.roots.countP (fun z => ∃ i, (q i).eval z ≠ 0)

theorem badCount_le (p : Polynomial ℂ) (q : I → Polynomial ℂ) :
    badCount p q ≤ p.natDegree := by
  classical
  rw [badCount, (IsAlgClosed.splits p).natDegree_eq_card_roots]
  exact Multiset.countP_le_card _ _

theorem common_iff {p : Polynomial ℂ} (hp : p.Monic) (q : I → Polynomial ℂ) :
    (∃ z, p.eval z = 0 ∧ ∀ i, (q i).eval z = 0) ↔ badCount p q < p.natDegree := by
  classical
  have h := badCount_le p q
  rw [lt_iff_le_and_ne, and_iff_right h, badCount, (IsAlgClosed.splits p).natDegree_eq_card_roots,
    ne_eq, Multiset.countP_eq_card]
  push Not
  simp only [Polynomial.mem_roots hp.ne_zero, Polynomial.IsRoot]

variable [Fintype I] {R S : Type*} [CommRing R] [CommRing S]

private def mix (q : I → Polynomial R) : Polynomial (MvPolynomial I R) :=
  1 + ∑ i, Polynomial.C (MvPolynomial.X i) * (q i).map MvPolynomial.C

private def factor (q : I → Polynomial ℂ) (z : ℂ) : MvPolynomial I ℂ :=
  1 + ∑ i, MvPolynomial.X i * MvPolynomial.C ((q i).eval z)

private theorem mix_eval (q : I → Polynomial ℂ) (z : ℂ) :
    (mix q).eval (MvPolynomial.C z) = factor q z := by
  simp [mix, factor, Polynomial.eval_finsetSum]

private theorem mix_degree {q : I → Polynomial R} {n : ℕ} (hq : ∀ i, (q i).natDegree ≤ n) :
    (mix q).natDegree ≤ n := by
  apply (Polynomial.natDegree_add_le _ _).trans
  refine max_le (by simp) (Polynomial.natDegree_sum_le_of_forall_le _ _ ?_)
  exact fun i _ => (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_map_le.trans (hq i))

private theorem factor_ne (q : I → Polynomial ℂ) (z : ℂ) : factor q z ≠ 0 := by
  intro h
  have := congrArg (MvPolynomial.eval 0) h
  simp [factor] at this

private theorem factor_degree (q : I → Polynomial ℂ) (z : ℂ)
    (h : ∃ i, (q i).eval z ≠ 0) : (factor q z).totalDegree = 1 := by
  classical
  have hl : (factor q z).totalDegree ≤ 1 := by
    apply (MvPolynomial.totalDegree_add _ _).trans
    refine max_le (by simp) (MvPolynomial.totalDegree_finsetSum_le ?_)
    exact fun i _ => (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  have hn : (factor q z).totalDegree ≠ 0 := by
    intro hz
    obtain ⟨i, hi⟩ := h
    have he := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hz
    have ha : MvPolynomial.eval (fun j => if j = i then 1 else 0) (factor q z) =
        MvPolynomial.eval 0 (factor q z) := by rw [he]; simp
    simp [factor, ite_mul] at ha
    exact hi ha
  omega

private theorem degree_prod (q : I → Polynomial ℂ) (s : Multiset ℂ) :
    (s.map (factor q)).prod ≠ 0 ∧
      (s.map (factor q)).prod.totalDegree = s.countP (fun z => ∃ i, (q i).eval z ≠ 0) := by
  classical
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons z s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    refine ⟨mul_ne_zero (factor_ne q z) ih.1, ?_⟩
    rw [MvPolynomial.totalDegree_mul_of_isDomain (factor_ne q z) ih.1, ih.2, Multiset.countP_cons]
    split_ifs with h
    · rw [factor_degree q z h, add_comm]
    · push Not at h
      simp [factor, h]

/-- This polynomial in the combination parameters specializes
along every coefficient ring homomorphism. -/
def rootTest (m n : ℕ) (p : Polynomial R) (q : I → Polynomial R) : MvPolynomial I R :=
  Polynomial.resultant (p.map MvPolynomial.C) (mix q) m n

theorem rootTest_degree {p : Polynomial ℂ} {q : I → Polynomial ℂ} {m n : ℕ}
    (hp : p.Monic) (hm : p.natDegree = m) (hn : ∀ i, (q i).natDegree ≤ n) :
    (rootTest m n p q).totalDegree = badCount p q := by
  let C : ℂ →+* MvPolynomial I ℂ := MvPolynomial.C
  have hs := IsAlgClosed.splits p
  have hd : (p.map C).natDegree = m := (Polynomial.natDegree_map C).trans hm
  unfold rootTest
  rw [← hd, Polynomial.resultant_eq_prod_eval _ _ _ (mix_degree hn) (hs.map C),
    (hp.map C).leadingCoeff, one_pow, one_mul, hs.roots_map C, Multiset.map_map]
  simp only [Function.comp_def, C, mix_eval]
  unfold badCount
  convert! (degree_prod q p.roots).2 using 1
  congr 1

theorem map_rootTest (f : R →+* S) (m n : ℕ) (p : Polynomial R) (q : I → Polynomial R) :
    MvPolynomial.map f (rootTest m n p q) =
      rootTest m n (p.map f) (fun i => (q i).map f) := by
  have he : (MvPolynomial.map f : MvPolynomial I R →+* MvPolynomial I S).comp MvPolynomial.C =
      MvPolynomial.C.comp f := RingHom.ext fun _ => MvPolynomial.map_C _ _
  unfold rootTest
  rw [← Polynomial.resultant_map_map]
  congr 1
  · rw [Polynomial.map_map, Polynomial.map_map, he]
  · unfold mix
    rw [Polynomial.map_add, Polynomial.map_one, Polynomial.map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [Polynomial.map_mul, Polynomial.map_C, MvPolynomial.map_X,
      Polynomial.map_map, Polynomial.map_map, he]

end

end ZilberPink.RootElimination
