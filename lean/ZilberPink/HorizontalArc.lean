import ZilberPink.SplitAnalytic
import ZilberPink.NegativeWeight
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Horizontal tangents and real analytic torus arcs

The Hodge operator at the imaginary unit preserves the moving
filtration. In a holomorphic frame agreeing with the splitting at
the origin, its matrix is block triangular nearby and diagonal at
the origin. Differentiating this change of frame compares the
operator tangent with the flag derivative. Transversality leaves
only adjacent indices, where the two eigenvalues are opposite.
-/

namespace ZilberPink.Coordinates

open Filter ZilberPink.SplitAnalytic
open scoped Topology

variable {r d : ℕ} (w : ℤ) (a : Fin r → ℤ)

/-- A real analytic arc through the identity built from two circle
elements, one moving in the given marking and one fixed. -/
noncomputable def horizontalArc (H : Vec d → Mat r) (v : Vec d) (s : ℝ) : Mat r :=
  torusOperator w a (H ((s : ℂ) • v)) Complex.I * torusOperator w a (H 0) Complex.I⁻¹

private theorem operator_mul_inv {B : Mat r} (h : B.det ≠ 0) {z : ℂ} (hz : z ≠ 0) :
    torusOperator w a B z * torusOperator w a B z⁻¹ = 1 := by
  have he := adjoint_one w a B (isUnit_iff_ne_zero.mpr h) hz
  change torusOperator w a B z * 1 * torusOperator w a B z⁻¹ = 1 at he
  rwa [mul_one] at he

theorem horizontalArc_zero (H : Vec d → Mat r) (v : Vec d) (h : (H 0).det ≠ 0) :
    horizontalArc w a H v 0 = 1 := by
  simp only [horizontalArc, Complex.ofReal_zero, zero_smul]
  exact operator_mul_inv w a h Complex.I_ne_zero

private noncomputable def chi (p : ℤ) : ℂ := Complex.I ^ p * (star Complex.I) ^ (w - p)

private theorem chi_ne (p : ℤ) : chi w p ≠ 0 :=
  mul_ne_zero (zpow_ne_zero _ Complex.I_ne_zero) (zpow_ne_zero _ (by simp))

private theorem chi_next (p : ℤ) : chi w (p + 1) = -chi w p := by
  have hn : star Complex.I ≠ 0 := by simp
  have he : Complex.I * (star Complex.I)⁻¹ = -1 := by simp
  unfold chi
  rw [show w - (p + 1) = (w - p) + -1 by omega, zpow_add₀ Complex.I_ne_zero, zpow_add₀ hn,
    zpow_one, zpow_neg_one, mul_mul_mul_comm, he, mul_neg_one]

theorem torusOperator_mem_parabolic {B : Mat r} (h : B.det ≠ 0) (z : ℂ) :
    torusOperator w a B z ∈ parabolic a B := by
  rintro p _ ⟨u, hu, rfl⟩
  rw [Matrix.mulVec_mulVec, torusOperator, mul_assoc,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h), mul_one, ← Matrix.mulVec_mulVec]
  refine ⟨_, fun i hi => ?_, rfl⟩
  rw [Matrix.mulVec_diagonal, hu i hi, mul_zero]

variable {w a} {Q : Matrix (Fin r) (Fin r) ℚ} {A B F H : Vec d → Mat r}

/-- Differentiate entrywise along a real line through the origin. -/
private noncomputable def speed (A : Vec d → Mat r) (v : Vec d) : Mat r :=
  fun i j => deriv (fun s : ℝ => A (s • v) i j) 0

private theorem analytic_line (v : Vec d) : AnalyticAt ℝ (fun s : ℝ => s • v) 0 :=
  analyticAt_id.smul analyticAt_const

private theorem tendsto_line (v : Vec d) : Tendsto (fun s : ℝ => s • v) (𝓝 0) (𝓝 0) := by
  simpa only [zero_smul] using (analytic_line v).continuousAt.tendsto

private theorem analytic_along (ha : AnalyticMatrix A 0) (v : Vec d) (i j : Fin r) :
    AnalyticAt ℝ (fun s : ℝ => A (s • v) i j) 0 :=
  (ha i j).comp_of_eq (analytic_line v) (zero_smul ℝ v)

private theorem speed_mul (ha : AnalyticMatrix A 0) (hb : AnalyticMatrix B 0) (v : Vec d) :
    speed (fun t => A t * B t) v = speed A v * B 0 + A 0 * speed B v := by
  ext i j
  have h (k : Fin r) := (analytic_along ha v i k).fun_mul (analytic_along hb v k j)
  simp only [speed, Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  rw [deriv_fun_sum (fun k _ => (h k).differentiableAt)]
  apply Finset.sum_congr rfl
  intro k _
  rw [deriv_fun_mul (analytic_along ha v i k).differentiableAt
    (analytic_along hb v k j).differentiableAt, zero_smul]

private theorem speed_congr (he : A =ᶠ[𝓝 (0 : Vec d)] B) (v : Vec d) : speed A v = speed B v := by
  ext i j
  have h : (fun s : ℝ => A (s • v) i j) =ᶠ[𝓝 0] (fun s : ℝ => B (s • v) i j) :=
    ((tendsto_line v).eventually he).mono (fun _ ht => congrArg (fun T : Mat r => T i j) ht)
  exact h.deriv_eq

private theorem speed_eq_tangent (hb : HorizontalFrame a H F) (v : Vec d) :
    speed F v = tangent F v := by
  have hs : HasDerivAt (fun s : ℝ => s • v) v 0 := by
    simpa only [one_smul, id_eq] using (hasDerivAt_id (0 : ℝ)).smul_const v
  ext i j
  have hd := (hb.analytic i j).differentiableAt.hasFDerivAt.restrictScalars ℝ
  exact (hd.comp_hasDerivAt_of_eq 0 hs (zero_smul ℝ v).symm).deriv

theorem HorizontalFrame.horizontalArc_analyticAt (hb : HorizontalFrame a H F)
    (hp : ∀ᶠ t in 𝓝 (0 : Vec d), Polarized w a Q (H t)) (v : Vec d) (i j : Fin r) :
    AnalyticAt ℝ (fun s : ℝ => horizontalArc w a H v s i j) 0 := by
  have ht : AnalyticMatrix (fun t => torusOperator w a (H t) Complex.I) 0 :=
    (hb.eventually_torusOperator_analyticAt hp).self_of_nhds Complex.I
  exact analytic_along (ht.mul (AnalyticMatrix.const (torusOperator w a (H 0) Complex.I⁻¹))) v i j

/-- The derivative in the moving frame has no filtration-lowering
entries. The splitting frame need not vary continuously. -/
private theorem speed_operator_lower (hb : HorizontalFrame a H F)
    (hp : ∀ᶠ t in 𝓝 (0 : Vec d), Polarized w a Q (H t)) (v : Vec d)
    {i j : Fin r} (hij : a i < a j) :
    speed (fun t => (F t)⁻¹ * torusOperator w a (H t) Complex.I * F t) v i j = 0 := by
  have he : ∀ᶠ t in 𝓝 (0 : Vec d),
      ((F t)⁻¹ * torusOperator w a (H t) Complex.I * F t) i j = 0 := by
    filter_upwards [hb.flags, hp] with t ht hpol
    have hm : torusOperator w a (H t) Complex.I ∈ parabolic a (F t) := by
      intro p
      rw [ht.2 p]
      exact torusOperator_mem_parabolic w a hpol.basis Complex.I p
    have hl := (lowerCoordinates_eq_zero_iff a (F t) _ (isUnit_iff_ne_zero.mpr ht.1)).mpr hm
    exact congrFun hl ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩
  have h : (fun s : ℝ =>
      ((F (s • v))⁻¹ * torusOperator w a (H (s • v)) Complex.I * F (s • v)) i j)
      =ᶠ[𝓝 0] (fun _ => 0) := (tendsto_line v).eventually he
  unfold speed
  rw [h.deriv_eq, deriv_const]

/-- Differentiate the identity between the two expressions for
the action in a moving frame, then evaluate in the center frame. -/
private theorem speed_operator (hb : HorizontalFrame a H F)
    (hp : ∀ᶠ t in 𝓝 (0 : Vec d), Polarized w a Q (H t)) (h0 : F 0 = H 0) (v : Vec d) :
    let T := fun t => torusOperator w a (H t) Complex.I
    let D := Matrix.diagonal (fun j => chi w (a j))
    let S := (F 0)⁻¹ * tangent F v
    (F 0)⁻¹ * speed T v * F 0 + D * S =
      S * D + speed (fun t => (F t)⁻¹ * T t * F t) v := by
  intro T D S
  let R := fun t => (F t)⁻¹ * T t * F t
  have hu := isUnit_iff_ne_zero.mpr hb.flags.self_of_nhds.1
  have ht : AnalyticMatrix T 0 := (hb.eventually_torusOperator_analyticAt hp).self_of_nhds Complex.I
  have hf : AnalyticMatrix F 0 := fun i j => (hb.analytic i j).restrictScalars
  have hr : AnalyticMatrix R 0 := ((hf.inv hb.flags.self_of_nhds.1).mul ht).mul hf
  have hT : T 0 = F 0 * D * (F 0)⁻¹ := by rw [h0]; rfl
  have he : (F 0)⁻¹ * T 0 = D * (F 0)⁻¹ := by
    rw [hT, ← mul_assoc, ← mul_assoc, Matrix.nonsing_inv_mul _ hu, one_mul]
  have hR : R 0 = D := by
    unfold R
    rw [he, mul_assoc, Matrix.nonsing_inv_mul _ hu, mul_one]
  have hTF : (fun t => T t * F t) =ᶠ[𝓝 (0 : Vec d)] (fun t => F t * R t) := by
    filter_upwards [hb.flags] with t hft
    unfold R
    rw [← mul_assoc, ← mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hft.1), one_mul]
  have hh := speed_congr hTF v
  rw [speed_mul ht hf, speed_mul hf hr, hR, speed_eq_tangent hb] at hh
  have h := congrArg (fun Z : Mat r => (F 0)⁻¹ * Z) hh
  simp only [mul_add, ← mul_assoc, he, Matrix.nonsing_inv_mul _ hu, one_mul] at h
  rw [mul_assoc D] at h
  exact h

/-- In the quotient by the flag stabilizer the real arc tangent is
twice the horizontal tangent. The factor of two comes from the
opposite eigenvalues on consecutive Hodge indices. -/
theorem HorizontalFrame.horizontalArc_mod_parabolic (hb : HorizontalFrame a H F)
    (hp : ∀ᶠ t in 𝓝 (0 : Vec d), Polarized w a Q (H t)) (h0 : F 0 = H 0) (v : Vec d) :
    (show Mat r from fun i j => deriv (fun s : ℝ => horizontalArc w a H v s i j) 0) -
      (2 : ℂ) • (tangent F v * (F 0)⁻¹) ∈ parabolic a (F 0) := by
  let X : Mat r := fun i j => deriv (fun s : ℝ => horizontalArc w a H v s i j) 0
  let T := fun t => torusOperator w a (H t) Complex.I
  let C := torusOperator w a (H 0) Complex.I⁻¹
  let D := Matrix.diagonal (fun j => chi w (a j))
  let S := (F 0)⁻¹ * tangent F v
  let R := fun t => (F t)⁻¹ * T t * F t
  have hu := isUnit_iff_ne_zero.mpr hb.flags.self_of_nhds.1
  have ht : AnalyticMatrix T 0 := (hb.eventually_torusOperator_analyticAt hp).self_of_nhds Complex.I
  have hc : C * T 0 = 1 := by
    simpa only [inv_inv] using operator_mul_inv w a hp.self_of_nhds.basis (inv_ne_zero Complex.I_ne_zero)
  have hX : X = speed T v * C := by
    have hz : speed (fun _ : Vec d => C) v = 0 := by ext i j; simp [speed]
    change speed (fun t => T t * C) v = _
    rw [speed_mul ht (AnalyticMatrix.const C), hz, mul_zero, add_zero]
  have he : speed T v = X * T 0 := by rw [hX, mul_assoc, hc, mul_one]
  have hT : T 0 = F 0 * D * (F 0)⁻¹ := by rw [h0]; rfl
  have hL : (F 0)⁻¹ * speed T v * F 0 = ((F 0)⁻¹ * X * F 0) * D := by
    simp only [he, hT, mul_assoc, Matrix.nonsing_inv_mul _ hu, mul_one]
  have hS : (F 0)⁻¹ * (tangent F v * (F 0)⁻¹) * F 0 = S := by
    simp only [S, mul_assoc, Matrix.nonsing_inv_mul _ hu, mul_one]
  have hm : ((F 0)⁻¹ * X * F 0) * D + D * S = S * D + speed R v := by
    rw [← hL]
    exact speed_operator hb hp h0 v
  apply (lowerCoordinates_eq_zero_iff a (F 0) _ hu).mp
  rw [map_sub, map_smul, sub_eq_zero]
  funext ij
  obtain ⟨⟨i, j⟩, hij⟩ := ij
  have hl : a i < a j := (Finset.mem_filter.mp hij).2
  change ((F 0)⁻¹ * X * F 0) i j = 2 * ((F 0)⁻¹ * (tangent F v * (F 0)⁻¹) * F 0) i j
  rw [hS]
  have hz : speed R v i j = 0 := speed_operator_lower hb hp v hl
  have hh := congrArg (fun Y : Mat r => Y i j) hm
  simp only [Matrix.add_apply, D, Matrix.mul_diagonal, Matrix.diagonal_mul, hz, add_zero] at hh
  apply mul_right_cancel₀ (chi_ne w (a j))
  rw [eq_sub_of_add_eq hh]
  by_cases h : a j = a i + 1
  · rw [h, chi_next]
    ring
  · have hs : S i j = 0 :=
      (mem_step_iff a (F 0) hu _ _).mp (hb.horizontal v j) i (by omega)
    rw [hs, zero_mul, mul_zero, sub_zero, mul_zero, zero_mul]

end ZilberPink.Coordinates
