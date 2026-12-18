import ZilberPink.FlagSlice
import ZilberPink.LowerGrade
import ZilberPink.OrbitConstancy
import Mathlib.Analysis.Calculus.FDeriv.Bilinear

/-!
# Tangent bounds in a rational group orbit

Impose the prescribed unipotent entries and test the change
of grading modulo the Lie algebra. After differentiation the
commutator with the grading is injective on strictly lowering
matrices. Its value in the negative adjoint weights of the
Lie algebra bounds the kernel by the orbit rank.
-/

namespace ZilberPink.Coordinates.LowerGauge

open Module
open scoped Matrix.Norms.Elementwise

variable {r m : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
  {C : Mat r} {G : Set (Mat r)}

private noncomputable def diagonal (w : ℤ) (a : Fin r → ℤ) : Mat r :=
  Matrix.diagonal (fun j => ((2 * a j - w : ℤ) : ℂ))

private noncomputable def bracket (w : ℤ) (a : Fin r → ℤ) : Mat r →L[ℂ] Mat r :=
  LinearMap.toContinuousLinearMap
    (LinearMap.mulRight ℂ (diagonal w a) - LinearMap.mulLeft ℂ (diagonal w a))

private theorem bracket_apply (R : Mat r) :
    bracket w a R = R * diagonal w a - diagonal w a * R := rfl

private theorem bracket_one : bracket w a (1 : Mat r) = 0 := by simp [bracket_apply]

private theorem bracket_grade (R : Mat r) (hR : R.det ≠ 0) :
    sandwich C C⁻¹ (bracket w a R * R⁻¹) = grade w a (C * R) - grade w a C := by
  change C * ((R * diagonal w a - diagonal w a * R) * R⁻¹) * C⁻¹ = _
  simp only [sub_mul, mul_sub, grade, diagonal, Matrix.mul_inv_rev, mul_assoc,
    R.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hR), mul_one]

private theorem analytic_inv : AnalyticAt ℂ (fun R : Mat r => R⁻¹) 1 := by
  let e := (finBasis ℂ (Mat r)).equivFun.toContinuousLinearEquiv
  let F := fun t => 1 + e.symm t
  let q := fun R => e (R - 1)
  have hf : AnalyticAt ℂ F 0 := analyticAt_const.add (e.symm.toContinuousLinearMap.analyticAt _)
  have hq : AnalyticAt ℂ q 1 :=
    (e.toContinuousLinearMap.analyticAt _).comp (analyticAt_id.sub analyticAt_const)
  have hm : ∀ i j, AnalyticAt ℂ (fun t => F t i j) 0 :=
    fun i => analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hf i)
  have ha : AnalyticAt ℂ (fun t => (F t)⁻¹) 0 := by
    change AnalyticAt ℂ (fun t i j => (F t)⁻¹ i j) 0
    exact analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr (analytic_inverse_frame hm (by simp [F]) i)
  simpa [Function.comp_def, F, q] using ha.comp_of_eq hq (by simp [q])

private noncomputable def product : Mat r →L[ℂ] Mat r →L[ℂ] Mat r :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp (LinearMap.mul ℂ (Mat r)))

private theorem analytic_derivative (L : (Mat r × Mat r) →L[ℂ] Vec m) :
    let g := fun R => L (R - 1, bracket w a R * R⁻¹)
    AnalyticAt ℂ g 1 ∧ ∀ U, fderiv ℂ g 1 U = L (U, bracket w a U) := by
  let B := product (r := r)
  have ha : AnalyticAt ℂ (fun R : Mat r => bracket w a R * R⁻¹) 1 :=
    (B.analyticAt_bilinear _).comp (((bracket w a).analyticAt _).prod analytic_inv)
  refine ⟨(L.analyticAt _).comp ((analyticAt_id.sub analyticAt_const).prod ha), fun U => ?_⟩
  have hi := hasFDerivAt_id (𝕜 := ℂ) (1 : Mat r)
  have hf := (hi.sub_const 1).prodMk (B.hasFDerivAt_of_bilinear (bracket w a).hasFDerivAt
    analytic_inv.differentiableAt.hasFDerivAt)
  have h := DFunLike.congr_fun (L.hasFDerivAt.comp _ hf).fderiv U
  change fderiv ℂ (fun R => L (R - 1, bracket w a R * R⁻¹)) 1 U =
    L (U, bracket w a 1 * fderiv ℂ (fun R : Mat r => R⁻¹) 1 U + bracket w a U * 1⁻¹) at h
  simpa only [bracket_one, zero_mul, inv_one, mul_one, zero_add] using h

private theorem exists_tests (hG : RationalGroup G) (C : Mat r) (a : Fin r → ℤ) :
    ∃ (m : ℕ) (L : (Mat r × Mat r) →L[ℂ] Vec m), ∀ S T, L (S, T) = 0 ↔
      (∀ i j, a j ≤ a i → S i j = 0) ∧ sandwich C C⁻¹ T ∈ lieSpace hG := by
  let I := {ij : Fin r × Fin r // a ij.2 ≤ a ij.1}
  let A : Mat r →ₗ[ℂ] (I → ℂ) :=
    { toFun := fun S i => S i.val.1 i.val.2
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let D := (lieSpace hG).mkQ.comp (sandwich C C⁻¹)
  let E := (I → ℂ) × (Mat r ⧸ lieSpace hG)
  let e := (finBasis ℂ E).equivFun
  let L := e.toLinearMap.comp (A.prodMap D)
  refine ⟨finrank ℂ E, LinearMap.toContinuousLinearMap L, fun S T => ?_⟩
  change e (A S, (lieSpace hG).mkQ (sandwich C C⁻¹ T)) = 0 ↔ _
  rw [e.map_eq_zero_iff]
  have hh : (lieSpace hG).mkQ (sandwich C C⁻¹ T) = 0 ↔ sandwich C C⁻¹ T ∈ lieSpace hG := by
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
  exact ⟨fun h => ⟨fun i j hij => congrFun (congrArg Prod.fst h) ⟨(i, j), hij⟩, hh.mp (congrArg Prod.snd h)⟩,
    fun h => Prod.ext (funext fun i => h.1 _ _ i.property) (hh.mpr h.2)⟩

private theorem kernel_bound (hG : RationalGroup G) (hC : C.det ≠ 0)
    (K : Submodule ℂ (Mat r))
    (hK : ∀ U ∈ K, (∀ i j, a j ≤ a i → U i j = 0) ∧
      sandwich C C⁻¹ (bracket w a U) ∈ lieSpace hG) :
    (finrank ℂ K : ℤ) ≤ Filtered.rank (parabolicSpace a C) (lieSpace hG) := by
  obtain ⟨W⟩ := exists_weights a
  let N := negative w C W
  let H := (lieSpace hG).map N
  let L := (sandwich C C⁻¹).comp (bracket w a).toLinearMap
  let f : K →ₗ[ℂ] H := ((N.comp L).comp K.subtype).codRestrict H fun U =>
    ⟨L U, (hK _ U.property).2, rfl⟩
  have hu := isUnit_iff_ne_zero.mpr hC
  have hi : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro U hU
    have hzero : N (L U.val) = 0 := congrArg Subtype.val hU
    have hc : sandwich C⁻¹ C (L U.val) = bracket w a U.val := by
      change C⁻¹ * (C * bracket w a U.val * C⁻¹) * C = _
      simp only [mul_assoc, C.nonsing_inv_mul hu, mul_one, Matrix.nonsing_inv_mul_cancel_left _ _ hu]
    apply Subtype.ext
    ext i j
    change U.val i j = 0
    by_cases hj : a j ≤ a i
    · exact (hK _ U.property).1 i j hj
    · have he := negative_entry w C W hu (L U.val) i j
      rw [show negative w C W = N from rfl, hzero, map_zero, Matrix.zero_apply,
        if_pos (lt_of_not_ge hj), hc, bracket_apply, Matrix.sub_apply, diagonal,
        Matrix.mul_diagonal, Matrix.diagonal_mul] at he
      have hn : ((2 * a j - w : ℤ) : ℂ) ≠ ((2 * a i - w : ℤ) : ℂ) := by
        exact_mod_cast (show 2 * a j - w ≠ 2 * a i - w by omega)
      have he' : U.val i j * (((2 * a j - w : ℤ) : ℂ) - ((2 * a i - w : ℤ) : ℂ)) = 0 := by
        rw [mul_sub, mul_comm (U.val i j) ((2 * a i - w : ℤ) : ℂ)]
        exact he.symm
      exact (mul_eq_zero.mp he').resolve_right (sub_ne_zero.mpr hn)
  have hb : finrank ℂ K ≤ finrank ℂ H := LinearMap.finrank_le_finrank_of_injective hi
  have he := Filtered.map_add_kernel N (lieSpace hG)
  rw [show N.ker = parabolicSpace a C from negative_ker W hC] at he
  unfold H at hb
  unfold Filtered.rank
  omega

/-- Necessary equations for polarized flags whose torus lies in a
fixed rational group. Different splittings can use different
polarizations. The kernel bound uses the central flag. -/
theorem exists_group_equations (hG : RationalGroup G) (hC : Polarized w a Q C)
    (ht : hodgeTorus w a C ⊆ G) :
    ∃ (m : ℕ) (g : Mat r → Vec m), AnalyticAt ℂ g 1 ∧ g 1 = 0 ∧
      (finrank ℂ (fderiv ℂ g 1).ker : ℤ) ≤ Filtered.rank (parabolicSpace a C) (lieSpace hG) ∧
      ∀ R : Mat r, R.det ≠ 0 → (∀ i j, a j ≤ a i → R i j = (1 : Mat r) i j) →
      ∀ {P : Matrix (Fin r) (Fin r) ℚ} {D : Mat r}, Polarized w a P D → hodgeTorus w a D ⊆ G →
        (∀ p, step a (C * R) p = step a D p) → g R = 0 := by
  obtain ⟨m, L, hL⟩ := exists_tests hG C a
  let g := fun R => L (R - 1, bracket w a R * R⁻¹)
  obtain ⟨ha, hd⟩ := analytic_derivative (w := w) (a := a) L
  refine ⟨m, g, ha, ?_, ?_, ?_⟩
  · simp only [g, sub_self, bracket_one, zero_mul]
    exact map_zero L
  · exact kernel_bound hG hC.basis _ (fun U hU => (hL _ _).mp ((hd U).symm.trans hU))
  · intro R hR hl P D hD ht' he
    apply (hL _ _).mpr
    refine ⟨fun i j hij => sub_eq_zero.mpr (hl i j hij), ?_⟩
    rw [bracket_grade R hR]
    have hu := isUnit_iff_ne_zero.mpr hR
    have hi := (R.isUnit_nonsing_inv_det hu).ne_zero
    have hg := hG.lower_gauge_mem_of_torus hC ht hi (inv_lower hR hl) hD ht'
      (by rwa [R.nonsing_inv_nonsing_inv hu])
    simpa only [R.nonsing_inv_nonsing_inv hu] using
      (hG.lower_grade_mem_iff hC ht hi (inv_lower hR hl)).mpr hg

end ZilberPink.Coordinates.LowerGauge
