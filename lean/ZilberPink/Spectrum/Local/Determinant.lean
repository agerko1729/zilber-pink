import ZilberPink.Spectrum.Determinant
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.MeanInequalities

/-!
# Determinants with a low-rank perturbation

The expansion by rows permits rescaling the contribution of the
low-rank matrix. At archimedean places we bound the total squared
entry norm, retaining the factor from the size of the matrix.
-/

namespace ZilberPink.Spectrum
open Matrix
open scoped ComplexOrder
open private kept_rows from ZilberPink.Spectrum.Determinant
noncomputable section

variable {β K : Type*} [Fintype β] [DecidableEq β] [Field K]
local notation "d" => Fintype.card β

omit [DecidableEq β] in
private theorem prod_le_average [Nonempty β] (f : β → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∏ i, f i ≤ ((∑ i, f i) / d)^d := by
  have hd : 0 < d := Fintype.card_pos
  have hp : 0 ≤ ∏ i, f i := Finset.prod_nonneg (fun i _ => hf i)
  have h := Real.geom_mean_le_arith_mean Finset.univ (fun _ : β => 1) f
    (fun _ _ => zero_le_one) (by simpa using hd) (fun i _ => hf i)
  simp only [Real.rpow_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, one_mul] at h
  have h' := pow_le_pow_left₀ (Real.rpow_nonneg hp _) h d
  rwa [Real.rpow_inv_natCast_pow hp hd.ne'] at h'

/-- Arithmetic-geometric mean on the eigenvalues of the Gram matrix. -/
theorem det_frobenius [Nonempty β] (M : Matrix β β ℂ) {a : ℝ} (ha : 0 ≤ a)
    (h : ∑ i, ∑ j, ‖M i j‖^2 ≤ a^2) : ‖M.det‖ ≤ (a / Real.sqrt d)^d := by
  have hp := Matrix.posSemidef_self_mul_conjTranspose M
  let f := hp.isHermitian.eigenvalues
  have hf : ∀ i, 0 ≤ f i := hp.eigenvalues_nonneg
  have ht : ∑ i, f i = ∑ i, ∑ j, ‖M i j‖^2 := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_sum, Complex.ofReal_pow]
    change (∑ i, (hp.isHermitian.eigenvalues i : ℂ)) = _
    trans (M * Mᴴ).trace
    · exact hp.isHermitian.trace_eq_sum_eigenvalues.symm
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.star_def, Complex.mul_conj']
  have he : ‖M.det‖^2 = ∏ i, f i := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_prod, Complex.ofReal_pow]
    change _ = ∏ i, (hp.isHermitian.eigenvalues i : ℂ)
    refine Eq.trans ?_ hp.isHermitian.det_eq_prod_eigenvalues
    rw [Matrix.det_mul, Matrix.det_conjTranspose,
      Complex.star_def, Complex.mul_conj']
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [he, pow_right_comm, div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  exact (prod_le_average f hf).trans (pow_le_pow_left₀
    (div_nonneg (Finset.sum_nonneg (fun i _ => hf i)) (Nat.cast_nonneg _))
    (div_le_div_of_nonneg_right (ht.le.trans h) (Nat.cast_nonneg _)) d)

private theorem piecewise_frobenius [Nonempty β] (Z E : Matrix β β K) (σ : K →+* ℂ)
    {η z e : ℝ} (hη : 1 ≤ η) (hz : 0 ≤ z) (he : 0 ≤ e)
    (hZ : ∑ i, ∑ j, ‖σ (Z i j)‖^2 ≤ z^2) (hE : ∑ i, ∑ j, ‖σ (E i j)‖^2 ≤ e^2)
    (s : Finset β) :
    ‖σ (Matrix.det (s.piecewise Z E))‖ ≤ η^Z.rank * ((z/η + e) / Real.sqrt d)^d := by
  let M : Matrix β β K := s.piecewise Z E
  change ‖σ M.det‖ ≤ _
  by_cases hm : M.det = 0
  · rw [hm, map_zero, norm_zero]; positivity
  have hs := kept_rows Z M s (fun i hi => by simp [M, hi]) hm
  have hη' : 0 < η := zero_lt_one.trans_le hη
  let b := fun i => if i ∈ s then (η : ℂ) else 1
  let N : Matrix β β ℂ := fun i j => if i ∈ s then σ (Z i j) / η else σ (E i j)
  have hv : σ.mapMatrix M = Matrix.diagonal b * N := by
    ext i j
    rw [Matrix.diagonal_mul]
    change σ (M i j) = b i * N i j
    by_cases hi : i ∈ s
    · simp [M, b, N, hi, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hη'.ne')]
    simp [M, b, N, hi]
  have hN : ∑ i, ∑ j, ‖N i j‖^2 ≤ (z/η + e)^2 := by
    calc
      _ ≤ ∑ i, ∑ j, (‖σ (Z i j)‖^2 / η^2 + ‖σ (E i j)‖^2) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        by_cases hi : i ∈ s
        · simp only [N, if_pos hi, norm_div, Complex.norm_real, Real.norm_of_nonneg hη'.le, div_pow]
          exact le_add_of_nonneg_right (sq_nonneg _)
        simp only [N, if_neg hi]
        exact le_add_of_nonneg_left (div_nonneg (sq_nonneg _) (sq_nonneg _))
      _ ≤ (z/η)^2 + e^2 := by
        simp only [Finset.sum_add_distrib, ← Finset.sum_div, div_pow]
        exact add_le_add (div_le_div_of_nonneg_right hZ (sq_nonneg _)) hE
      _ ≤ _ := by nlinarith only [mul_nonneg (div_nonneg hz hη'.le) he]
  rw [σ.map_det, hv, Matrix.det_mul, Matrix.det_diagonal, norm_mul]
  unfold b
  rw [Fintype.prod_ite_mem, Finset.prod_const, norm_pow, Complex.norm_real, Real.norm_of_nonneg hη'.le]
  exact mul_le_mul (pow_le_pow_right₀ hη hs) (det_frobenius N (by positivity) hN)
    (norm_nonneg _) (by positivity)

/-- At most rank(Z) rows of Z occur in a nonzero determinant term. -/
theorem det_perturb_frobenius [Nonempty β] (Z E : Matrix β β K) (σ : K →+* ℂ)
    {η z e : ℝ} (hη : 1 ≤ η) (hz : 0 ≤ z) (he : 0 ≤ e)
    (hZ : ∑ i, ∑ j, ‖σ (Z i j)‖^2 ≤ z^2) (hE : ∑ i, ∑ j, ‖σ (E i j)‖^2 ≤ e^2) :
    ‖σ (Z + E).det‖ ≤ η^Z.rank * (2 * (z/η + e) / Real.sqrt d)^d := by
  have h : (Z + E).det = ∑ s : Finset β, Matrix.det (s.piecewise Z E) :=
    Matrix.detRowAlternating.map_add_univ Z E
  rw [h, map_sum]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
    (fun s _ => piecewise_frobenius Z E σ hη hz he hZ hE s)).trans_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_finset, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat, mul_div_assoc, mul_pow]
  rw [mul_left_comm]

/-! ## Ultrametric estimates -/

variable (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v)
include hv

private theorem ultra_sum {α : Type*} (s : Finset α) (f : α → K) {a : ℝ}
    (ha : 0 ≤ a) (h : ∀ i ∈ s, v (f i) ≤ a) : v (∑ i ∈ s, f i) ≤ a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty, map_zero] using ha
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hv _ _).trans (max_le (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem det_ultra_rows (M : Matrix β β K) (b : β → ℝ) (h : ∀ i j, v (M i j) ≤ b i) :
    v M.det ≤ ∏ i, b i := by
  rw [← Matrix.det_transpose, Matrix.det_apply']
  refine ultra_sum v hv _ _ (Finset.prod_nonneg (fun i _ => (v.nonneg _).trans (h i i))) ?_
  intro π _
  have hh : v (∏ i, M i (π i)) ≤ ∏ i, b i := by
    rw [map_prod]
    exact Finset.prod_le_prod (fun _ _ => v.nonneg _) (fun i _ => h i (π i))
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with he | he <;> simpa [he, v.map_neg] using hh

theorem det_integral (M : Matrix β β K) (h : ∀ i j, v (M i j) ≤ 1) : v M.det ≤ 1 := by
  simpa only [Finset.prod_const_one] using det_ultra_rows v hv M (fun _ => 1) h

/-- At a finite place no combinatorial factor occurs. -/
theorem det_perturb_ultra (Z E : Matrix β β K)
    {η z e : ℝ} (hη : 1 ≤ η) (hz : 0 ≤ z) (he : 0 ≤ e)
    (hZ : ∀ i j, v (Z i j) ≤ z) (hE : ∀ i j, v (E i j) ≤ e) :
    v (Z + E).det ≤ η^Z.rank * (max (z/η) e)^d := by
  let b := max (z/η) e
  have hb : 0 ≤ b := he.trans (le_max_right _ _)
  have hη' : 0 < η := zero_lt_one.trans_le hη
  have hz' : z ≤ η*b := (div_le_iff₀' hη').mp (le_max_left _ _)
  let M (s : Finset β) : Matrix β β K := s.piecewise Z E
  have h : (Z + E).det = ∑ s, (M s).det := Matrix.detRowAlternating.map_add_univ Z E
  rw [h]
  refine ultra_sum v hv _ _ (by positivity) ?_
  intro s _
  by_cases hm : (M s).det = 0
  · rw [hm, map_zero]; positivity
  have hs := kept_rows Z (M s) s (fun i hi => by simp [M, hi]) hm
  let a := fun i => (if i ∈ s then η else 1) * b
  have ha (i j) : v (M s i j) ≤ a i := by
    by_cases hi : i ∈ s
    · simpa [M, a, hi] using (hZ i j).trans hz'
    simpa [M, a, hi] using (hE i j).trans (show e ≤ b from le_max_right _ _)
  refine (det_ultra_rows v hv (M s) a ha).trans ?_
  unfold a
  rw [Finset.prod_mul_distrib, Fintype.prod_ite_mem, Finset.prod_const, Finset.prod_const,
    Finset.card_univ]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hη hs) (pow_nonneg hb _)

end
end ZilberPink.Spectrum
