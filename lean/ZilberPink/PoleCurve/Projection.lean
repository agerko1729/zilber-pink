import ZilberPink.HeckeRatio.Bounds
import Mathlib.Analysis.Polynomial.CauchyBound

/-!
# Finite projections and growth on plane curves
-/

/-!
## A finite projection of a plane equation

Shear and translate the first coordinate to center the projection at an
algebraic point. A nonzero homogeneous part of maximal degree excludes
only finitely many integral slopes. The equation then has a constant,
nonzero leading coefficient in the second coordinate.
-/

namespace ZilberPink.Legendre.CM.PoleLimits

open Polynomial Node.HeckeTarget
noncomputable section

private abbrev Index := Fin 2 →₀ ℕ
private abbrev PlanePoly := MvPolynomial (Fin 2) Coeff
private abbrev Bivar := Polynomial (Polynomial Coeff)

private def deg (k : Index) := k 0 + k 1

private def topForm (F : PlanePoly) (d : ℕ) : Polynomial Coeff :=
  ∑ k ∈ F.support.filter (fun k => deg k = d), monomial (k 0) (F.coeff k)

private theorem topForm_ne {F : PlanePoly} {j : Index} (hj : j ∈ F.support) :
    topForm F (deg j) ≠ 0 := by
  classical
  have h : (topForm F (deg j)).coeff (j 0) = F.coeff j := by
    unfold topForm
    rw [finsetSum_coeff, Finset.sum_eq_single j]
    · simp
    · intro k hk hne
      have h0 : k 0 ≠ j 0 := by
        intro h0
        have hd := (Finset.mem_filter.mp hk).2
        unfold deg at hd
        have h1 : k 1 = j 1 := by omega
        apply hne
        ext i
        fin_cases i <;> assumption
      rw [coeff_monomial, if_neg h0]
    · exact fun h => (h (Finset.mem_filter.mpr ⟨hj, rfl⟩)).elim
  intro he
  rw [he, coeff_zero] at h
  exact (MvPolynomial.mem_support_iff.mp hj) h.symm

private def linear (a b t : Coeff) : Bivar := C (C t) * X + C (X + C (a - t * b))

private theorem linear_degree (a b t : Coeff) : (linear a b t).natDegree ≤ 1 := by
  refine (natDegree_add_le _ _).trans (max_le ?_ (by simp only [natDegree_C, Nat.zero_le]))
  exact (natDegree_C_mul_le ..).trans natDegree_X_le

private theorem linear_power (a b t : Coeff) (n : ℕ) :
    ((linear a b t) ^ n).coeff n = C (t ^ n) := by
  have h : (linear a b t).coeff 1 = C t := by simp [linear]
  simpa only [Nat.mul_one, h, map_pow] using
    (coeff_pow_of_natDegree_le (m := n) (linear_degree a b t))

private def term (F : PlanePoly) (a b t : Coeff) (k : Index) : Bivar :=
  C (C (F.coeff k)) * (linear a b t ^ k 0 * X ^ k 1)

private theorem term_degree (F : PlanePoly) (a b t : Coeff) (k : Index) :
    (term F a b t k).natDegree ≤ deg k := by
  refine (natDegree_C_mul_le ..).trans (natDegree_mul_le.trans (add_le_add ?_ (by simp)))
  simpa using natDegree_pow_le_of_le (k 0) (linear_degree a b t)

private theorem term_top (F : PlanePoly) (a b t : Coeff) (k : Index) :
    (term F a b t k).coeff (deg k) = C (F.coeff k * t ^ k 0) := by
  rw [term, deg, coeff_C_mul, coeff_mul_X_pow, linear_power, map_mul]

private def shear (F : PlanePoly) (a b t : Coeff) : Bivar :=
  ∑ k ∈ F.support, term F a b t k

private theorem shear_degree (F : PlanePoly) (a b t : Coeff) {d : ℕ}
    (hd : ∀ k ∈ F.support, deg k ≤ d) : (shear F a b t).natDegree ≤ d := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro n hn
  rw [shear, finsetSum_coeff]
  exact Finset.sum_eq_zero fun k hk =>
    coeff_eq_zero_of_natDegree_lt ((term_degree F a b t k).trans_lt ((hd k hk).trans_lt hn))

private theorem shear_top (F : PlanePoly) (a b t : Coeff) {d : ℕ}
    (hd : ∀ k ∈ F.support, deg k ≤ d) :
    (shear F a b t).coeff d = C ((topForm F d).eval t) := by
  rw [shear, finsetSum_coeff, topForm, eval_finsetSum, map_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k hk
  by_cases h : deg k = d
  · rw [if_pos h, eval_monomial, ← h, term_top]
  rw [if_neg h]
  exact coeff_eq_zero_of_natDegree_lt
    ((term_degree F a b t k).trans_lt (lt_of_le_of_ne (hd k hk) h))

private def value (u v : ℂ) : Bivar →+* ℂ :=
  eval₂RingHom (eval₂RingHom (algebraMap Coeff ℂ) u) v

private theorem value_const (u v : ℂ) (t : Coeff) : value u v (C (C t)) = (t : ℂ) := by
  simp [value]

private theorem value_linear (x y : ℂ) (a b t : Coeff) :
    value (x - a - t * (y - b)) y (linear a b t) = x := by
  simp [value, linear]
  ring

private theorem shear_eval (F : PlanePoly) (a b t : Coeff) (x y : ℂ) :
    value (x - a - t * (y - b)) y (shear F a b t) = MvPolynomial.aeval ![x, y] F := by
  rw [shear, map_sum, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  apply Finset.sum_congr rfl
  intro k _
  rw [term, map_mul, value_const, map_mul, map_pow, map_pow, value_linear, Fin.prod_univ_two]
  simp [value]

theorem finite_monic_fiber {P : Polynomial (Polynomial Coeff)} (hP : P.Monic) (u : ℂ) :
    {v : ℂ | P.eval₂ (eval₂RingHom (algebraMap Coeff ℂ) u) v = 0}.Finite := by
  let f := eval₂RingHom (algebraMap Coeff ℂ) u
  simpa only [IsRoot, eval_map] using finite_setOf_isRoot (hP.map f).ne_zero

/-- Outside any prescribed finite set of integral slopes one can make
the equation monic in the second coordinate. -/
theorem rotate {F : MvPolynomial (Fin 2) Coeff} (hF : F ≠ 0) (a b : Coeff) (E : Finset ℕ) :
    ∃ (l : ℕ) (P : Polynomial (Polynomial Coeff)), l ∉ E ∧ P.Monic ∧
      ∀ x y : ℂ, MvPolynomial.aeval ![x, y] F = 0 ↔
        P.eval₂ (eval₂RingHom (algebraMap Coeff ℂ) (x - a - l * (y - b))) y = 0 := by
  obtain ⟨j, hj, hd⟩ := F.support.exists_max_image deg (MvPolynomial.support_nonempty.mpr hF)
  let R := topForm F (deg j)
  have hR : R ≠ 0 := topForm_ne hj
  have he : {l : ℕ | R.eval (l : Coeff) = 0}.Finite :=
    (finite_setOf_isRoot hR).preimage (f := fun l : ℕ => (l : Coeff)) Nat.cast_injective.injOn
  obtain ⟨l, hl⟩ := (E.finite_toSet.union he).exists_notMem
  let t : Coeff := l
  let c := R.eval t
  have hc : c ≠ 0 := fun h => hl (.inr h)
  let P := C (C c⁻¹) * shear F a b t
  refine ⟨l, P, fun h => hl (.inl h), ?_, ?_⟩
  · refine monic_of_natDegree_le_of_coeff_eq_one (deg j)
      ((natDegree_C_mul_le ..).trans (shear_degree F a b t hd)) ?_
    unfold P
    rw [coeff_C_mul, shear_top F a b t hd]
    change C c⁻¹ * C c = 1
    rw [← map_mul, inv_mul_cancel₀ hc, map_one]
  intro x y
  have hcn : (↑(c⁻¹) : ℂ) ≠ 0 := fun h => inv_ne_zero hc (Subtype.ext h)
  change _ ↔ value (x - a - t * (y - b)) y P = 0
  unfold P
  rw [map_mul, value_const, shear_eval, mul_eq_zero, or_iff_right hcn]

end
end ZilberPink.Legendre.CM.PoleLimits

/-!
## Growth of a weighted polynomial on a monic plane equation

The Cauchy root bound supplies a weight for the second coordinate.
The first coordinate, used for the projection, has weight one.
-/

namespace ZilberPink.Legendre.CM.PoleLimits

open Polynomial Node.HeckeTarget
open scoped NNReal
noncomputable section

/-- Evaluation in the base coordinate. -/
abbrev baseEval (u : ℂ) := eval₂RingHom (algebraMap Coeff ℂ) u

/-- Evaluation on a plane with first coordinate the base of the projection. -/
def planeValue (P : Polynomial (Polynomial Coeff)) (u v : ℂ) := P.eval₂ (baseEval u) v

/-- A rational function with denominator a power of the projection. -/
def poleValue (n : ℕ) (F : MvPolynomial (Fin 2) Coeff) (u v : ℂ) :=
  MvPolynomial.aeval ![u, v] F / u ^ n

theorem plane_representation (P : Polynomial (Polynomial Coeff)) :
    ∃ F : MvPolynomial (Fin 2) Coeff, ∀ u v : ℂ, MvPolynomial.aeval ![u, v] F = planeValue P u v := by
  let φ := eval₂RingHom (MvPolynomial.C : Coeff →+* MvPolynomial (Fin 2) Coeff) (MvPolynomial.X 0)
  refine ⟨P.eval₂ φ (MvPolynomial.X 1), fun u v => ?_⟩
  let ψ := (MvPolynomial.aeval (R := Coeff) ![u, v]).toRingHom
  have he : ψ.comp φ = baseEval u := by ext <;> simp [ψ, φ, baseEval]
  change ψ _ = _
  rw [hom_eval₂, he, show ψ (MvPolynomial.X 1) = v from MvPolynomial.aeval_X _ _]
  rfl

theorem continuous_baseEval (p : Polynomial Coeff) : Continuous (fun u => baseEval u p) := by
  change Continuous (fun u : ℂ => p.eval₂ (algebraMap Coeff ℂ) u)
  simp only [eval₂_eq_sum_range]
  fun_prop

theorem continuous_planeValue (P : Polynomial (Polynomial Coeff)) :
    Continuous (fun z : ℂ × ℂ => planeValue P z.1 z.2) := by
  simp only [planeValue, eval₂_eq_sum_range]
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_baseEval (P.coeff i)).comp continuous_fst).mul (continuous_snd.pow i)

private theorem base_growth (p : Polynomial Coeff) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ u : ℂ, ‖baseEval u p‖ ≤ A * (max ‖u‖ 1) ^ p.natDegree := by
  refine ⟨∑ i ∈ Finset.range (p.natDegree + 1), ‖(p.coeff i : ℂ)‖, by positivity, fun u => ?_⟩
  change ‖p.eval₂ (algebraMap Coeff ℂ) u‖ ≤ _
  rw [eval₂_eq_sum_range, Finset.sum_mul]
  apply norm_sum_le_of_le
  intro i hi
  rw [norm_mul, norm_pow]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (pow_le_pow_left₀ (norm_nonneg u) (le_max_left _ _) _).trans
    (pow_le_pow_right₀ (le_max_right ..) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))

theorem monic_plane_growth {P : Polynomial (Polynomial Coeff)} (hP : P.Monic) :
    ∃ (A : ℝ) (d : ℕ), 0 ≤ A ∧ ∀ u v, planeValue P u v = 0 →
      ‖v‖ ≤ A * (max ‖u‖ 1) ^ d := by
  choose C hc hu using fun i => base_growth (P.coeff i)
  let s := Finset.range P.natDegree
  let D := ∑ i ∈ s, C i
  let d := s.sup fun i => (P.coeff i).natDegree
  have hD : 0 ≤ D := Finset.sum_nonneg fun i _ => hc i
  refine ⟨D + 1, d, by positivity, fun u v hv => ?_⟩
  let p := P.map (baseEval u)
  have hp : p.Monic := hP.map _
  have hr : p.IsRoot v := by rw [IsRoot.def, eval_map]; exact hv
  let R := (max ‖u‖ 1) ^ d
  have hR : 1 ≤ R := one_le_pow₀ (le_max_right ..)
  let b : ℝ≥0 := ⟨D * R, by positivity⟩
  have hb : p.cauchyBound ≤ b + 1 := by
    rw [cauchyBound, hp.leadingCoeff, nnnorm_one, div_one, show p.natDegree = _ from hP.natDegree_map _]
    apply add_le_add_left
    apply Finset.sup_le
    intro i hi
    rw [coeff_map]
    exact (hu i u).trans (mul_le_mul (Finset.single_le_sum (fun j _ => hc j) hi)
      (pow_le_pow_right₀ (le_max_right ..) (Finset.le_sup (f := fun j => (P.coeff j).natDegree) hi))
      (by positivity) hD)
  have h : ‖v‖ ≤ D * R + 1 := (hr.norm_lt_cauchyBound hp.ne_zero).le.trans hb
  exact h.trans (by rw [add_mul, one_mul]; exact add_le_add_right hR _)

theorem weighted_plane_growth (F : Polynomial (Polynomial Coeff)) {A : ℝ} (ha : 0 ≤ A)
    {n d : ℕ} (h : ∀ i ∈ F.support, (F.coeff i).natDegree + d * i ≤ n) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u v : ℂ, ‖v‖ ≤ A * (max ‖u‖ 1) ^ d →
      ‖planeValue F u v‖ ≤ B * (max ‖u‖ 1) ^ n := by
  choose C hc hu using fun i => base_growth (F.coeff i)
  refine ⟨∑ i ∈ F.support, C i * A ^ i, Finset.sum_nonneg (fun i _ => mul_nonneg (hc i)
    (pow_nonneg ha _)), fun u v hv => ?_⟩
  let M := max ‖u‖ 1
  have hM : 1 ≤ M := le_max_right ..
  rw [planeValue, eval₂_eq_sum, Polynomial.sum_def, Finset.sum_mul]
  apply norm_sum_le_of_le
  intro i hi
  rw [norm_mul, norm_pow]
  calc
    _ ≤ (C i * M ^ (F.coeff i).natDegree) * (A * M ^ d) ^ i :=
      mul_le_mul (hu i u) (pow_le_pow_left₀ (norm_nonneg v) hv _) (by positivity)
        (mul_nonneg (hc i) (by positivity))
    _ = C i * A ^ i * M ^ ((F.coeff i).natDegree + d * i) := by rw [mul_pow, pow_add, pow_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM (h i hi)) (mul_nonneg (hc i) (by positivity))

end
end ZilberPink.Legendre.CM.PoleLimits
