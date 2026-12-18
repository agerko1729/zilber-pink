import ZilberPink.FlagOrbitDerivative
import ZilberPink.LieInclusion

/-!
# Detecting lowering changes of frame by the grading

In a polarized reference splitting the detecting tensor is supported
in weight zero. A lowering unipotent change preserves these
coordinates. If the new torus stabilizes the line, any surviving
weight-zero coordinate forces the circle to fix the tensor.
-/

namespace ZilberPink.Coordinates

open Tensor

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {B R : Mat r} {G : Set (Mat r)}
    {Q : Matrix (Fin r) (Fin r) ℚ}

private theorem Tensor.LineDetector.balanced_of_nonzero_coordinate (D : LineDetector G)
    (hB : B.det ≠ 0) (hT : hodgeTorus w a B ⊆ G)
    {s : Word r D.m D.k} (hs : weight w a s = 0)
    (hv : (rho D.m D.k B⁻¹).mulVec D.v s ≠ 0) : Balanced w a B D.v := by
  apply (circle_fixed_iff w a hB D.v).mp
  intro t ht ht'
  obtain ⟨_, c, _, hc⟩ := (D.detects _).mp (hT (torusOperator_mem w a B hB ht))
  have he := congrArg (rho D.m D.k B⁻¹).mulVec hc
  rw [rho_torusOperator _ _ _ _ _ ht ht', ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, ← rho_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hB),
    rho_one, Matrix.one_mulVec, Matrix.mulVec_smul] at he
  have he' := congrFun he s
  simp only [Matrix.mulVec_diagonal, hs, zpow_zero, Pi.smul_apply, smul_eq_mul] at he'
  rw [← mul_right_cancel₀ hv he', one_smul] at hc
  exact hc

/-- Only the reference splitting needs to be polarized. -/
theorem RationalGroup.lower_grade_mem_iff (hG : RationalGroup G) (hB : Polarized w a Q B)
    (hT : hodgeTorus w a B ⊆ G) (hR : R.det ≠ 0)
    (hl : ∀ i j, a j ≤ a i → R i j = (1 : Mat r) i j) :
    grade w a (B * R⁻¹) - grade w a B ∈ lieSpace hG ↔ B * R * B⁻¹ ∈ G := by
  have ub := isUnit_iff_ne_zero.mpr hB.basis
  have ur := isUnit_iff_ne_zero.mpr hR
  have hC : (B * R⁻¹).det ≠ 0 := by
    rw [Matrix.det_mul]
    exact mul_ne_zero hB.basis (R.isUnit_nonsing_inv_det ur).ne_zero
  have hg : grade w a B ∈ lieSpace hG :=
    (hG.grade_mem_iff hB.basis hB.basis hT).mpr (pointGroup_le w a B hG hT)
  constructor
  · intro he
    have hc := (lieSpace hG).add_mem he hg
    rw [sub_add_cancel] at hc
    have hTC := (torus_le_pointGroup w a (B * R⁻¹)).trans
      ((hG.grade_mem_iff hC hB.basis hT).mp hc)
    obtain ⟨D⟩ := exists_lineDetector hG
    let v := (rho D.m D.k B⁻¹).mulVec D.v
    have hv : ∀ s, weight w a s ≠ 0 → v s = 0 := D.balanced_of_torus hB hT
    have hrec : (rho D.m D.k B).mulVec v = D.v := by
      rw [show v = (rho D.m D.k B⁻¹).mulVec D.v from rfl, Matrix.mulVec_mulVec, ← rho_mul,
        B.mul_nonsing_inv ub, rho_one, Matrix.one_mulVec]
    obtain ⟨s, hs⟩ : ∃ s, v s ≠ 0 := by
      by_contra! hn
      apply D.ne
      rw [← hrec, show v = 0 from funext hn, Matrix.mulVec_zero]
    have hs' : weight w a s = 0 := by_contra fun h => hs (hv s h)
    have heq : (rho D.m D.k (B * R⁻¹)⁻¹).mulVec D.v = (rho D.m D.k R).mulVec v := by
      rw [Matrix.mul_inv_rev, R.nonsing_inv_nonsing_inv ur, rho_mul, ← Matrix.mulVec_mulVec]
    have hcoord : (rho D.m D.k (B * R⁻¹)⁻¹).mulVec D.v s ≠ 0 := by
      rw [heq]
      change ∑ t, rho D.m D.k R s t * v t ≠ 0
      rw [Finset.sum_eq_single s, rho_diag_eq_one (fun i => by simp [hl i i le_rfl]), one_mul]
      · exact hs
      · intro t _ ht
        by_cases h : rho D.m D.k R s t = 0
        · rw [h, zero_mul]
        · have hlt := (rho_eq_or_weight_lt (w := w) hl h).resolve_left ht.symm
          rw [hv t (by omega), mul_zero]
      · simp
    have hb := D.balanced_of_nonzero_coordinate hC hTC hs' hcoord
    have hfix : (rho D.m D.k R).mulVec v = v :=
      fixed_of_lowering hl hv (fun t ht => by rw [← heq]; exact hb t ht.ne)
    apply (D.detects _).mpr
    refine ⟨?_, 1, one_ne_zero, ?_⟩
    · rw [Matrix.det_mul, Matrix.det_mul]
      exact mul_ne_zero (mul_ne_zero hB.basis hR) (B.isUnit_nonsing_inv_det ub).ne_zero
    · rw [rho_mul, rho_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, one_smul]
      change (rho D.m D.k B).mulVec ((rho D.m D.k R).mulVec v) = D.v
      rw [hfix, hrec]
  · intro hm
    let U := B * R * B⁻¹
    have hu : sandwich U⁻¹ U 1 = 1 := by
      change U⁻¹ * 1 * U = 1
      rw [mul_one, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hG.det_ne hm))]
    have he : sandwich U⁻¹ U (grade w a B) = grade w a (B * R⁻¹) := by
      change U⁻¹ * grade w a B * U = _
      simp only [U, grade, Matrix.mul_inv_rev, B.nonsing_inv_nonsing_inv ub,
        R.nonsing_inv_nonsing_inv ur, mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ ub]
    apply (lieSpace hG).sub_mem _ hg
    rw [← he]
    exact hG.sandwich_lie (hG.inv_mem hm) hm hu hg

/-- In the reference splitting the difference has only strictly negative weights. -/
theorem lower_grade_entry (w : ℤ) (hB : B.det ≠ 0) (hR : R.det ≠ 0)
    (hl : ∀ i j, a j ≤ a i → R i j = (1 : Mat r) i j)
    {i j : Fin r} (hij : a j ≤ a i) :
    sandwich B⁻¹ B (grade w a (B * R⁻¹) - grade w a B) i j = 0 := by
  classical
  let E := sandwich B⁻¹ B (grade w a (B * R⁻¹) - grade w a B)
  let D := Matrix.diagonal (fun k => ((2 * a k - w : ℤ) : ℂ))
  have ub := isUnit_iff_ne_zero.mpr hB
  have ur := isUnit_iff_ne_zero.mpr hR
  have he : R * E = D * R - R * D := by
    change R * (B⁻¹ * ((B * R⁻¹) * D * (B * R⁻¹)⁻¹ - B * D * B⁻¹) * B) = _
    simp only [mul_sub, sub_mul, Matrix.mul_inv_rev, R.nonsing_inv_nonsing_inv ur,
      mul_assoc, Matrix.nonsing_inv_mul _ ub, mul_one, Matrix.nonsing_inv_mul_cancel_left _ _ ub,
      Matrix.mul_nonsing_inv_cancel_left _ _ ur]
  have hz (k : Fin r) (hk : a j ≤ a k) : (R * E) k j = 0 := by
    rw [he, Matrix.sub_apply, show D = Matrix.diagonal _ from rfl,
      Matrix.diagonal_mul, Matrix.mul_diagonal, hl k j hk]
    by_cases h : k = j <;> simp [Matrix.one_apply, h]
  change E i j = 0
  by_contra hn
  let S := Finset.univ.filter (fun k => a j ≤ a k ∧ E k j ≠ 0)
  have hi : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hn⟩
  obtain ⟨k, hk, hmax⟩ := S.exists_max_image a ⟨i, hi⟩
  obtain ⟨hk, hk'⟩ := (Finset.mem_filter.mp hk).2
  apply hk'
  rw [← hz k hk, Matrix.mul_apply, Finset.sum_eq_single k]
  · simp [hl k k le_rfl]
  · intro l _ hne
    by_cases hh : a l ≤ a k
    · simp [hl k l hh, hne.symm]
    · have hh' : E l j = 0 := by
        by_contra h
        exact hh (hmax l (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.trans (le_of_not_ge hh), h⟩))
      rw [hh', mul_zero]
  · simp

end ZilberPink.Coordinates
