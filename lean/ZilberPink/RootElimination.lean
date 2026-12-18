import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Analysis.Analytic.Polynomial
import ZilberPink.ComplexGerms
import ZilberPink.RootResultant

/-!
# Polynomial equations for a common root

The first polynomial is monic of fixed degree. The remaining
tests have bounded degree and may vanish identically. High
degree coefficients of the resultant in the combination
parameters give equations on all input coefficients.
-/

namespace ZilberPink.RootElimination

open Filter ComplexGerms
open scoped Topology

noncomputable section

variable {I : Type*} {m n : ℕ}

private theorem degree_tests {R : Type*} [CommRing R] (P : MvPolynomial I R) (k : ℕ) :
    ∃ T : Finset R, ∀ f : R →+* ℂ,
      (MvPolynomial.map f P).totalDegree < k ↔ ∀ t ∈ T, f t = 0 := by
  classical
  by_cases hk : k = 0
  · exact ⟨{1}, by simp [hk]⟩
  let d := fun s : I →₀ ℕ => s.sum fun _ e => e
  let A := P.support.filter fun s => k ≤ d s
  refine ⟨A.image fun s => P.coeff s, fun f => ?_⟩
  constructor
  · rintro h _ ht
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
    rw [← MvPolynomial.coeff_map]
    by_contra hn
    exact (not_le_of_gt h) ((Finset.mem_filter.mp hs).2.trans
      (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hn)))
  · intro h
    apply (Finset.sup_lt_iff (Nat.pos_of_ne_zero hk)).mpr
    intro s hs
    change d s < k
    by_contra! hn
    have he := MvPolynomial.mem_support_iff.mp hs
    rw [MvPolynomial.coeff_map] at he
    have hs' : s ∈ P.support := MvPolynomial.mem_support_iff.mpr fun hz => he (hz ▸ map_zero f)
    exact he (h _ (Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨hs', hn⟩, rfl⟩))

/-- The first block lists coefficients of the monic polynomial.
Each other block lists coefficients of one test. -/
abbrev Slot (I : Type*) (m n : ℕ) := Option I × Fin (m + n + 1)

def coefficients (m n : ℕ) (p : Polynomial ℂ) (q : I → Polynomial ℂ) : Slot I m n → ℂ :=
  fun t => (t.1.elim p q).coeff t.2.val

private def universal (m n : ℕ) (i : Option I) : Polynomial (MvPolynomial (Slot I m n) ℂ) := by
  classical
  exact Polynomial.ofFn (m + n + 1) fun j => MvPolynomial.X (i, j)

private theorem map_universal {p : Polynomial ℂ} {q : I → Polynomial ℂ}
    (hm : p.natDegree = m) (hn : ∀ i, (q i).natDegree ≤ n) (i : Option I) :
    (universal m n i).map (MvPolynomial.eval (coefficients m n p q)) = i.elim p q := by
  classical
  have hb : (i.elim p q).natDegree < m + n + 1 := by
    cases i with
    | none => change p.natDegree < _; omega
    | some i => change (q i).natDegree < _; have := hn i; omega
  ext j
  rw [Polynomial.coeff_map]
  by_cases hj : j < m + n + 1
  · simp [universal, hj, coefficients]
  · rw [universal, Polynomial.ofFn_coeff_eq_zero_of_ge _ (le_of_not_gt hj), map_zero,
      Polynomial.coeff_eq_zero_of_natDegree_lt (hb.trans_le (le_of_not_gt hj))]

variable [Finite I]

/-- Finite equations on coefficients for a bound on the number
of roots, counted with multiplicity, where some test fails. -/
theorem count_tests (m n k : ℕ) :
    ∃ T : Finset (MvPolynomial (Slot I m n) ℂ),
      ∀ (p : Polynomial ℂ) (q : I → Polynomial ℂ), p.Monic → p.natDegree = m →
        (∀ i, (q i).natDegree ≤ n) →
        (badCount p q < k ↔ ∀ t ∈ T, MvPolynomial.eval (coefficients m n p q) t = 0) := by
  letI := Fintype.ofFinite I
  let P := rootTest m n (universal m n none) (fun i : I => universal m n (some i))
  obtain ⟨T, hT⟩ := degree_tests P k
  refine ⟨T, fun p q hp hm hn => ?_⟩
  rw [← hT, ← rootTest_degree hp hm hn]
  simp only [P, map_rootTest, map_universal hm hn, Option.elim_none, Option.elim_some]

/-- The equations depend on the index set and the two degree
bounds. They work for all coefficient tuples simultaneously. -/
theorem coefficient_tests (m n : ℕ) :
    ∃ T : Finset (MvPolynomial (Slot I m n) ℂ),
      ∀ (p : Polynomial ℂ) (q : I → Polynomial ℂ), p.Monic → p.natDegree = m →
        (∀ i, (q i).natDegree ≤ n) →
        ((∃ z, p.eval z = 0 ∧ ∀ i, (q i).eval z = 0) ↔
          ∀ t ∈ T, MvPolynomial.eval (coefficients m n p q) t = 0) := by
  obtain ⟨T, hT⟩ := count_tests (I := I) m n m
  refine ⟨T, fun p q hp hm hn => ?_⟩
  rw [common_iff hp q, hm, hT p q hp hm hn]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {x : E} {p : E → Polynomial ℂ} {q : I → E → Polynomial ℂ}

theorem analytic_count_tests (hp : ∀ᶠ y in 𝓝 x, (p y).Monic ∧ (p y).natDegree = m)
    (hq : ∀ i, ∀ᶠ y in 𝓝 x, (q i y).natDegree ≤ n)
    (hap : ∀ j, AnalyticAt ℂ (fun y => (p y).coeff j) x)
    (haq : ∀ i j, AnalyticAt ℂ (fun y => (q i y).coeff j) x) (k : ℕ) :
    ZerosAt {y | badCount (p y) (fun i => q i y) < k} x := by
  classical
  obtain ⟨T, hT⟩ := count_tests (I := I) m n k
  let c := fun y => coefficients m n (p y) (fun i => q i y)
  let g := fun t y => MvPolynomial.eval (c y) t
  have ha : ∀ i, AnalyticAt ℂ (fun y => c y i) x := by
    rintro ⟨_ | i, j⟩
    · exact hap j
    · exact haq i j
  refine ⟨T.image g, ?_, ?_⟩
  · rintro _ hf
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hf
    exact AnalyticAt.aeval_mvPolynomial ha t
  · filter_upwards [hp, eventually_all.mpr hq] with y hy h
    rw [Finset.forall_mem_image]
    exact hT _ _ hy.1 hy.2 h

/-- Eliminate the root variable from holomorphic equations
polynomial in that variable, with one monic equation. -/
theorem analytic_tests (hp : ∀ᶠ y in 𝓝 x, (p y).Monic ∧ (p y).natDegree = m)
    (hq : ∀ i, ∀ᶠ y in 𝓝 x, (q i y).natDegree ≤ n)
    (hap : ∀ k, AnalyticAt ℂ (fun y => (p y).coeff k) x)
    (haq : ∀ i k, AnalyticAt ℂ (fun y => (q i y).coeff k) x) :
    ZerosAt {y | ∃ z, (p y).eval z = 0 ∧ ∀ i, (q i y).eval z = 0} x := by
  refine (analytic_count_tests hp hq hap haq m).congr ?_
  filter_upwards [hp] with y hy
  simp only [common_iff hy.1, hy.2]

end

end ZilberPink.RootElimination
