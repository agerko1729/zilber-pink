import ZilberPink.WeilHarmonicGrade
import ZilberPink.WeilDiskForm

/-!
# The antiholomorphic logarithmic derivative

Conjugation fixes the metric and reverses the grading.
-/

namespace ZilberPink.Coordinates.WeilHarmonic

open Matrix Filter Set Function Energy.Dirichlet PuncturedLine SplitAnalytic
open scoped Matrix.Norms.Frobenius Topology ComplexOrder

noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {B : ℂ → Mat r} {x : ℂ}

def conjugateMatrix (r : ℕ) : Mat r →L[ℝ] Mat r :=
  LinearMap.toContinuousLinearMap {
    toFun := fun A => A.map (starRingEnd ℂ)
    map_add' := by intro A B; ext; simp
    map_smul' := by intro c A; ext; simp }

theorem conjugateMatrix_mul (L K : Mat r) :
    conjugateMatrix r (L*K) = conjugateMatrix r L * conjugateMatrix r K := by
  change (L*K).map (starRingEnd ℂ) = L.map (starRingEnd ℂ) * K.map (starRingEnd ℂ)
  exact Matrix.map_mul

theorem conjugateMatrix_I (L : Mat r) :
    conjugateMatrix r (Complex.I • L) = -(Complex.I • conjugateMatrix r L) := by
  ext i j
  change star (Complex.I * L i j) = -(Complex.I * star (L i j))
  simp

theorem grade_conj {C : Mat r} (hC : Polarized w a Q C) :
    conjugateMatrix r (grade w a C) = -grade w a C := by
  apply matrix_eq_of_piece (a := a) hC.basis
  intro p v hv
  have he := grade_piece w hC.basis (hC.realForm _ _ hv)
  have ht : star ((grade w a C).mulVec (star v)) = (conjugateMatrix r (grade w a C)).mulVec (star (star v)) :=
    funext fun i => (starRingEnd ℂ).map_mulVec _ _ i
  rw [he,star_smul,star_star] at ht
  rw [← ht,neg_mulVec,grade_piece w hC.basis hv,← neg_smul]
  congr 1
  rw [show 2*(w-p)-w = -(2*p-w) by omega,Int.cast_neg,star_neg]
  simp

theorem metric_conj {C : Mat r} (hC : Polarized w a Q C) :
    conjugateMatrix r (weilForm w a Q C) = weilForm w a Q C := by
  ext i j
  exact Complex.conj_eq_iff_im.mpr (DiskMetric.weil_im_zero hC i j)

theorem W_neg {T : ℂ → Mat r} (t : ℂ × ℂ) (h : Smooth T x) :
    W t (-T) x = -W t T x := by
  simpa only [neg_one_smul] using W_scale t (-1 : ℂ) h

theorem anti_grade (h : ∀ᶠ z in 𝓝 x, HorizontalAt w a Q B z) :
    Energy.Dirichlet.speed (metric w a Q B) (bar hol) x = W (bar hol) (grading w a B) x := by
  let H := metric w a Q B
  let A := grading w a B
  have hg : MetricGerm H x := germ h
  have ha : Smooth A x := smooth_grade h
  have hr : conjugateMatrix r ∘ H =ᶠ[𝓝 x] H := h.mono fun _ ht => metric_conj ht.1
  have hi : conjugateMatrix r ∘ A =ᶠ[𝓝 x] -A := h.mono fun _ ht => grade_conj ht.1
  have hu := W_anti (conjugateMatrix r) conjugateMatrix_I hol hg.smooth hr
  have hv := W_anti (conjugateMatrix r) conjugateMatrix_I hol ha hi
  rw [W_neg _ ha] at hv
  have he : W hol H x = H x * (-W hol A x) := by
    rw [← speed_grade h]
    change W hol H x = H x * ((H x)⁻¹ * W hol H x)
    rw [← mul_assoc,mul_nonsing_inv _ hg.unit,one_mul]
  have ht : W (bar hol) H x = H x * W (bar hol) A x := calc
    _ = conjugateMatrix r (W hol H x) := hu.symm
    _ = conjugateMatrix r (H x * (-W hol A x)) := congrArg (conjugateMatrix r) he
    _ = conjugateMatrix r (H x) * (-conjugateMatrix r (W hol A x)) := by
      rw [conjugateMatrix_mul,map_neg]
    _ = _ := congrArg₂ (· * ·) hr.eq_of_nhds ((congrArg Neg.neg hv).trans (neg_neg _))
  change (H x)⁻¹ * W (bar hol) H x = _
  rw [ht,← mul_assoc,nonsing_inv_mul _ hg.unit,one_mul]

end
end ZilberPink.Coordinates.WeilHarmonic
