import ZilberPink.HomogeneousEquations
import ZilberPink.PrimeChartDefs

/-!
# The prime ideal of a projective subvariety on an affine chart

Use the normalized coordinates on a standard open. Homogenizing
an equation makes its zero set relatively closed there. On
irreducible closed subsets meeting the chart, the resulting
prime ideals reverse and reflect inclusion.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open MvPolynomial Set

variable {n : ℕ}

/-- Homogenize each component up to the total degree using the
coordinate equal to one on the chart. -/
private theorem exists_chart_equation (j : Fin n) (p : MvPolynomial (Fin n) ℂ) :
    ∃ q : MvPolynomial (Fin n) ℂ, q.IsHomogeneous p.totalDegree ∧
      ∀ v : Vec n, v j = 1 → eval v q = eval v p := by
  let R := Finset.range (p.totalDegree + 1)
  let f := fun d => homogeneousComponent d p * X j ^ (p.totalDegree - d)
  refine ⟨∑ d ∈ R, f d, IsHomogeneous.sum R f p.totalDegree ?_, ?_⟩
  · intro d hd
    have h := (homogeneousComponent_isHomogeneous d p).mul (isHomogeneous_X_pow j (p.totalDegree - d))
    rwa [Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hd))] at h
  · intro v hv
    simp only [map_sum, f, map_mul, map_pow, eval_X, hv, one_pow, mul_one]
    rw [← map_sum, sum_homogeneousComponent]

variable {X : Type} [TopologicalSpace X] (M : ProjectiveModel X n)

private theorem closed_form {p : MvPolynomial (Fin n) ℂ} {d : ℕ} (h : p.IsHomogeneous d) :
    IsClosed {x | eval (M.rep x) p = 0} := by
  apply (M.closed_iff _).mpr
  refine ⟨{v | eval v p = 0}, ⟨⟨{p}, by simp⟩, ?_⟩, rfl⟩
  intro v hv a _
  change eval (a • v) p = 0
  rw [Chow.eval_smul_of_homogeneous h, hv, mul_zero]

private theorem closed_denom (j : Fin n) : IsClosed {x | M.rep x j = 0} := by
  simpa only [eval_X] using M.closed_form (isHomogeneous_X ℂ j)

private theorem chart_zero_iff {j : Fin n} {x : X} {p : MvPolynomial (Fin n) ℂ} {d : ℕ}
    (h : p.IsHomogeneous d) (hx : M.rep x j ≠ 0) :
    eval (M.chart j x) p = 0 ↔ eval (M.rep x) p = 0 := by
  have he : M.chart j x = (M.rep x j)⁻¹ • M.rep x := funext fun i => div_eq_inv_mul _ _
  rw [he, Chow.eval_smul_of_homogeneous h, mul_eq_zero,
    or_iff_right (pow_ne_zero _ (inv_ne_zero hx))]

/-- A polynomial equation on the chart, extended by including the
entire complement of the chart. -/
theorem isClosed_chart_equation (j : Fin n) (p : MvPolynomial (Fin n) ℂ) :
    IsClosed {x | M.rep x j ≠ 0 → eval (M.chart j x) p = 0} := by
  obtain ⟨q, hq, he⟩ := exists_chart_equation j p
  have h : {x | M.rep x j ≠ 0 → eval (M.chart j x) p = 0} =
      {x | M.rep x j = 0} ∪ {x | eval (M.rep x) q = 0} := by
    ext x
    by_cases hx : M.rep x j = 0
    · simp [hx]
    · simpa [hx, he (M.chart j x) (div_self hx)] using M.chart_zero_iff hq hx
  rw [h]
  exact (M.closed_denom j).union (M.closed_form hq)

noncomputable def chartIdeal (j : Fin n) (Z : Set X) : Ideal (MvPolynomial (Fin n) ℂ) :=
  ⨅ x ∈ Z, ⨅ (_ : M.rep x j ≠ 0), RingHom.ker (eval (M.chart j x))

theorem mem_chartIdeal (j : Fin n) (Z : Set X) (p : MvPolynomial (Fin n) ℂ) :
    p ∈ M.chartIdeal j Z ↔ ∀ x ∈ Z, M.rep x j ≠ 0 → eval (M.chart j x) p = 0 := by
  simp only [chartIdeal, Ideal.mem_iInf, RingHom.mem_ker]

theorem isPrime_chartIdeal (j : Fin n) (Z : Subvariety X)
    (hj : ∃ x ∈ (Z : Set X), M.rep x j ≠ 0) : (M.chartIdeal j Z).IsPrime := by
  constructor
  · intro h
    obtain ⟨x, hx, hxj⟩ := hj
    have h₁ : 1 ∈ M.chartIdeal j Z := by rw [h]; trivial
    exact one_ne_zero ((map_one _).symm.trans ((M.mem_chartIdeal j Z 1).mp h₁ x hx hxj))
  · intro p q hpq
    rw [M.mem_chartIdeal] at hpq
    rw [M.mem_chartIdeal, M.mem_chartIdeal]
    apply isPreirreducible_iff_isClosed_union_isClosed.mp Z.isIrreducible.2
      _ _ (M.isClosed_chart_equation j p) (M.isClosed_chart_equation j q)
    intro x hx
    by_cases hxj : M.rep x j = 0
    · exact Or.inl (fun hn => (hn hxj).elim)
    have h := hpq x hx hxj
    rw [map_mul, mul_eq_zero] at h
    exact h.imp (fun hp _ => hp) (fun hq _ => hq)

/-- The affine prime of normalized chart coordinates of points of `Z`. -/
noncomputable def chartPrime (j : Fin n) (Z : Subvariety X)
    (hj : ∃ x ∈ (Z : Set X), M.rep x j ≠ 0) : PrimeChart.Spec n :=
  ⟨M.chartIdeal j Z, M.isPrime_chartIdeal j Z hj⟩

theorem mem_chartPrime (j : Fin n) (Z : Subvariety X)
    (hj : ∃ x ∈ (Z : Set X), M.rep x j ≠ 0) (p : MvPolynomial (Fin n) ℂ) :
    p ∈ (M.chartPrime j Z hj).asIdeal ↔
      ∀ x ∈ (Z : Set X), M.rep x j ≠ 0 → eval (M.chart j x) p = 0 :=
  M.mem_chartIdeal j Z p

theorem chartPrime_le_iff {j : Fin n} {Z W : Subvariety X}
    (hz : ∃ x ∈ (Z : Set X), M.rep x j ≠ 0) (hw : ∃ x ∈ (W : Set X), M.rep x j ≠ 0) :
    M.chartPrime j W hw ≤ M.chartPrime j Z hz ↔ Z ≤ W := by
  constructor
  · intro h
    have hs : (Z : Set X) ⊆ (W : Set X) ∪ {x | M.rep x j = 0} := by
      intro x hx
      by_cases hj : M.rep x j = 0
      · exact Or.inr hj
      left
      by_contra hn
      obtain ⟨p, d, hp, he, hne⟩ := M.exists_homogeneous_separator W.isClosed hn
      have hm := (M.mem_chartPrime j W hw p).mpr fun y hy hyj =>
        (M.chart_zero_iff hp hyj).mpr (he y hy)
      exact hne ((M.chart_zero_iff hp hj).mp ((M.mem_chartPrime j Z hz p).mp (h hm) x hx hj))
    rcases isPreirreducible_iff_isClosed_union_isClosed.mp Z.isIrreducible.2
      _ _ W.isClosed (M.closed_denom j) hs with h' | h'
    · exact h'
    · obtain ⟨x, hx, hxj⟩ := hz
      exact (hxj (h' hx)).elim
  · intro h p hp
    exact (M.mem_chartPrime j Z hz p).mpr fun x hx => (M.mem_chartPrime j W hw p).mp hp x (h hx)

theorem chartPrime_lt_iff {j : Fin n} {Z W : Subvariety X}
    (hz : ∃ x ∈ (Z : Set X), M.rep x j ≠ 0) (hw : ∃ x ∈ (W : Set X), M.rep x j ≠ 0) :
    M.chartPrime j W hw < M.chartPrime j Z hz ↔ Z < W := by
  rw [lt_iff_le_not_ge, M.chartPrime_le_iff, M.chartPrime_le_iff, lt_iff_le_not_ge]

end ZilberPink.Coordinates.ProjectiveModel
