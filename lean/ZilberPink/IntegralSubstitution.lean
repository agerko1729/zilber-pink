import ZilberPink.IntegralLowHeight
import Mathlib.Data.Finsupp.Weight
import Mathlib.Algebra.MvPolynomial.Monad

/-!
# Integral tests under a fixed polynomial substitution

With finitely many input variables and a degree bound, substitution is
linear on a finite list of coefficients. Their growth exponent is unchanged.
-/

noncomputable section

namespace ZilberPink.Precision

open Filter MvPolynomial

variable {I J : Type} [Finite I]

private def mass (q : MvPolynomial J ℤ) : ℝ :=
  ∑ e ∈ q.support, ‖((q.coeff e : ℤ) : ℂ)‖

private theorem mass_nonneg (q : MvPolynomial J ℤ) : 0 ≤ mass q :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

private theorem coeff_le_mass (q : MvPolynomial J ℤ) (e : J →₀ ℕ) :
    ‖((q.coeff e : ℤ) : ℂ)‖ ≤ mass q := by
  classical
  by_cases h : e ∈ q.support
  · exact Finset.single_le_sum (f := fun d => ‖((q.coeff d : ℤ) : ℂ)‖) (fun _ _ => norm_nonneg _) h
  · rw [notMem_support_iff.mp h, Int.cast_zero, norm_zero]
    exact mass_nonneg q

theorem integral_substitution_bound (S : I → MvPolynomial J ℤ) (D : ℕ) :
    ∃ (d : ℕ) (B : ℝ), 0 ≤ B ∧ ∀ (p : MvPolynomial I ℤ), p.totalDegree ≤ D →
      (bind₁ S p).totalDegree ≤ d ∧ ∀ H : ℝ, (∀ e, ‖((p.coeff e : ℤ) : ℂ)‖ ≤ H) →
        ∀ e, ‖(((bind₁ S p).coeff e : ℤ) : ℂ)‖ ≤ B * H := by
  classical
  let A := (Finsupp.finite_of_degree_le (σ := I) D).toFinset
  let Q (v : I →₀ ℕ) := ∏ i ∈ v.support, S i ^ v i
  refine ⟨A.sup (fun v => (Q v).totalDegree), ∑ v ∈ A, mass (Q v),
    Finset.sum_nonneg (fun _ _ => mass_nonneg _), ?_⟩
  intro p hp
  have hs : p.support ⊆ A := fun v hv => (Set.Finite.mem_toFinset _).mpr ((le_totalDegree hv).trans hp)
  have he : bind₁ S p = ∑ v ∈ p.support, C (p.coeff v) * Q v := by
    conv_lhs => rw [p.as_sum, map_sum]
    simp only [bind₁_monomial, Q]
  rw [he]
  constructor
  · apply totalDegree_finsetSum_le
    intro v hv
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact Finset.le_sup (f := fun v => (Q v).totalDegree) (hs hv)
  · intro H hH e
    have hpos : 0 ≤ H := (norm_nonneg _).trans (hH 0)
    simp only [coeff_sum, coeff_C_mul, Int.cast_sum, Int.cast_mul]
    calc
      _ ≤ ∑ v ∈ p.support, ‖((p.coeff v : ℤ) : ℂ) * (((Q v).coeff e : ℤ) : ℂ)‖ :=
        norm_sum_le _ _
      _ ≤ ∑ v ∈ p.support, H * mass (Q v) := by
        apply Finset.sum_le_sum
        intro v _
        rw [norm_mul]
        exact mul_le_mul (hH v) (coeff_le_mass (Q v) e) (norm_nonneg _) hpos
      _ ≤ ∑ v ∈ A, H * mass (Q v) := Finset.sum_le_sum_of_subset_of_nonneg hs
        (fun v _ _ => mul_nonneg hpos (mass_nonneg _))
      _ = _ := by rw [← Finset.mul_sum, mul_comm]

open scoped Classical in
/-- A fixed integral substitution preserves the low height conclusion for
lists of bounded degree and polynomially growing integer coefficients. -/
theorem lowHeightList_bind₁_of_integral (S : I → MvPolynomial J ℤ)
    {l : Filter ℕ} {u : ℕ → ℕ} {E : ℕ → Finset (MvPolynomial I ℤ)} {D N : ℕ} {C : ℝ}
    (hu : Tendsto u l atTop)
    (hd : ∀ᶠ a in l, ∀ p ∈ E a, p.totalDegree ≤ D)
    (hh : ∀ᶠ a in l, ∀ p ∈ E a, ∀ e, ‖((p.coeff e : ℤ) : ℂ)‖ ≤ C * (1 + (u a : ℝ)) ^ N) :
    LowHeightList l u (fun a => (E a).image (fun p => map (Int.castRingHom ℂ) (bind₁ S p))) := by
  obtain ⟨d, B, _, h⟩ := integral_substitution_bound S D
  let F (a : ℕ) := (E a).image (bind₁ S)
  have hd' : ∀ᶠ a in l, ∀ q ∈ F a, q.totalDegree ≤ d := by
    filter_upwards [hd] with a ha q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    exact (h p (ha p hp)).1
  have hh' : ∀ᶠ a in l, ∀ q ∈ F a, ∀ e, ‖((q.coeff e : ℤ) : ℂ)‖ ≤ B * C * (1 + (u a : ℝ)) ^ N := by
    filter_upwards [hd, hh] with a hda hha q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    rw [mul_assoc]
    exact (h p (hda p hp)).2 _ (hha p hp)
  simpa only [F, Finset.image_image, Function.comp_def] using lowHeightList_of_integral hu hd' hh'

end ZilberPink.Precision
