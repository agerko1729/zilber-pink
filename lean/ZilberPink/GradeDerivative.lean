import ZilberPink.HodgeGrading

/-!
# Derivatives of the grading

A differentiable family of diagonalizable matrices with fixed
spectrum has zero derivative within each eigenspace, in the basis
at the center. The spectral projections, up to nonzero constants,
are polynomial functions of the matrices. No continuity of the
moving eigenbasis is assumed.
-/

namespace ZilberPink.Coordinates

open Filter Matrix
open scoped Topology

variable {r : ℕ}

private noncomputable def spectral (B : Mat r) (e : Fin r → ℂ) : Mat r :=
  B * diagonal e * B⁻¹

private theorem spectral_step {B : Mat r} (hB : B.det ≠ 0) (e f : Fin r → ℂ) (c : ℂ) :
    spectral B (fun i => (e i - c) * f i) = spectral B e * spectral B f - c • spectral B f := by
  have h : diagonal (fun i => (e i - c) * f i) =
      diagonal e * diagonal f - c • diagonal f := by
    rw [diagonal_mul_diagonal]
    ext i j
    by_cases he : i = j <;> simp [he, sub_mul]
  unfold spectral
  rw [h]
  simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_assoc]
  rw [← mul_assoc B⁻¹ B, B.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hB), one_mul]

private def coeff (e : Fin r → ℂ) (s : Finset (Fin r)) (i : Fin r) : ℂ :=
  ∏ j ∈ s, (e i - e j)

private theorem product_deriv {A B : ℝ → Mat r} {X Y : Mat r}
    (ha : ∀ i j, HasDerivAt (fun t => A t i j) (X i j) 0)
    (hb : ∀ i j, HasDerivAt (fun t => B t i j) (Y i j) 0) (i j : Fin r) :
    HasDerivAt (fun t => (A t * B t) i j) ((X * B 0 + A 0 * Y) i j) 0 := by
  simp only [Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun l _ => (ha i l).fun_mul (hb l j)

variable {D : ℝ → Mat r} {e : Fin r → ℂ}

private theorem spectral_diff (hD : ∀ᶠ t in 𝓝 (0 : ℝ), (D t).det ≠ 0)
    (ha : ∀ i j, DifferentiableAt ℝ (fun t => spectral (D t) e i j) 0) (s : Finset (Fin r)) :
    ∀ i j, DifferentiableAt ℝ (fun t => spectral (D t) (coeff e s) i j) 0 := by
  induction s using Finset.induction_on with
  | empty =>
    intro i j
    have he : (fun t => spectral (D t) (coeff e ∅) i j) =ᶠ[𝓝 0] fun _ => (1 : Mat r) i j := by
      filter_upwards [hD] with t ht
      have hc : coeff e ∅ = fun _ => 1 := by ext l; simp [coeff]
      rw [spectral, hc, diagonal_one, mul_one, (D t).mul_nonsing_inv (isUnit_iff_ne_zero.mpr ht)]
    exact (differentiableAt_const _).congr_of_eventuallyEq he
  | @insert l s hl ih =>
    have hc : coeff e (insert l s) = fun i => (e i - e l) * coeff e s i := by
      funext i
      simp only [coeff, Finset.prod_insert hl]
    let A := fun t => spectral (D t) e
    let E := fun t => spectral (D t) (coeff e s)
    intro i j
    have he : (fun t => spectral (D t) (coeff e (insert l s)) i j) =ᶠ[𝓝 0]
        fun t => (A t * E t) i j - e l * E t i j := by
      filter_upwards [hD] with t ht
      rw [hc, spectral_step ht]
      rfl
    have hp : DifferentiableAt ℝ (fun t => (A t * E t) i j) 0 := by
      simp only [Matrix.mul_apply]
      exact DifferentiableAt.fun_sum fun p _ => (ha i p).fun_mul (ih p j)
    exact (hp.sub ((ih i j).const_mul (e l))).congr_of_eventuallyEq he

private theorem isospectral_deriv {X : Mat r}
    (hD : ∀ᶠ t in 𝓝 (0 : ℝ), (D t).det ≠ 0)
    (ha : ∀ i j, HasDerivAt (fun t => spectral (D t) e i j) (X i j) 0)
    {i j : Fin r} (hij : e i = e j) : ((D 0)⁻¹ * X * D 0) i j = 0 := by
  classical
  let s := Finset.univ.filter (fun l => e l ≠ e j)
  let f := coeff e s
  have hj : f j ≠ 0 := Finset.prod_ne_zero_iff.mpr fun l hl =>
    sub_ne_zero.mpr (Finset.mem_filter.mp hl).2.symm
  have hf : (fun l => (e l - e j) * f l) = 0 := by
    funext l
    by_cases h : e l = e j
    · simp [h]
    · have hl : l ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
      have hz : f l = 0 := Finset.prod_eq_zero hl (sub_self _)
      simp [hz]
  let A := fun t => spectral (D t) e
  let E := fun t => spectral (D t) f
  have he : ∀ᶠ t in 𝓝 (0 : ℝ), A t * E t = e j • E t := by
    filter_upwards [hD] with t ht
    apply sub_eq_zero.mp
    rw [← spectral_step ht, hf]
    simp [spectral]
  let Y : Mat r := fun p q => deriv (fun t => E t p q) 0
  have hd (p q) : HasDerivAt (fun t => E t p q) (Y p q) 0 :=
    (spectral_diff hD (fun i j => (ha i j).differentiableAt) s p q).hasDerivAt
  have he' : X * E 0 + A 0 * Y = e j • Y := by
    ext p q
    have hh : (fun t => (A t * E t) p q) =ᶠ[𝓝 0] (fun t => e j * E t p q) :=
      he.mono (fun _ h => congrArg (fun M : Mat r => M p q) h)
    exact ((product_deriv ha hd p q).congr_of_eventuallyEq hh.symm).unique ((hd p q).const_mul _)
  let B := D 0
  have hu : IsUnit B.det := isUnit_iff_ne_zero.mpr hD.self_of_nhds
  have hout : (B⁻¹ * X * B) * diagonal f + diagonal e * (B⁻¹ * Y * B) =
      e j • (B⁻¹ * Y * B) := by
    have h := congrArg (fun M : Mat r => B⁻¹ * M * B) he'
    change B⁻¹ * (X * (B * diagonal f * B⁻¹) + (B * diagonal e * B⁻¹) * Y) * B =
      B⁻¹ * (e j • Y) * B at h
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_assoc,
      B.nonsing_inv_mul hu, mul_one] at h ⊢
    rwa [← mul_assoc B⁻¹ B, B.nonsing_inv_mul hu, one_mul] at h
  have h := congrArg (fun M : Mat r => M i j) hout
  simp only [Matrix.add_apply, mul_diagonal, diagonal_mul, Matrix.smul_apply, smul_eq_mul, hij,
    add_eq_right] at h
  exact (mul_eq_zero.mp h).resolve_right hj

/-- The derivative of the grading has zero blocks within each Hodge
summand. Only the grading needs to be differentiable. -/
theorem grade_deriv_zero {w : ℤ} {a : Fin r → ℤ} (hD : ∀ᶠ t in 𝓝 (0 : ℝ), (D t).det ≠ 0)
    (hg : ∀ i j, DifferentiableAt ℝ (fun t => grade w a (D t) i j) 0) {i j : Fin r}
    (hij : a i = a j) :
    let X : Mat r := fun p q => deriv (fun t => grade w a (D t) p q) 0
    ((D 0)⁻¹ * X * D 0) i j = 0 :=
  isospectral_deriv (e := fun l => ((2 * a l - w : ℤ) : ℂ)) hD
    (fun p q => (hg p q).hasDerivAt) (congrArg (fun b : ℤ => ((2 * b - w : ℤ) : ℂ)) hij)

end ZilberPink.Coordinates
