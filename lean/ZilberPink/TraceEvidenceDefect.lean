import ZilberPink.TraceEvidenceSegment

/-!
# Integrable defects along an ordinary segment

The matrix along the real parameter need only be continuous up to the
ends and differentiable in the interior.
-/

namespace ZilberPink.Fuchsian.Infinitesimal.TraceEvidence

open Filter Function Set Metric PathCover Coordinates DiskFlow Matrix
open scoped Topology Matrix.Norms.Frobenius
noncomputable section
variable {r : ℕ} {P : Finset ℂ} {A B F U : ℂ → Mat r}

local instance : ENormedAddMonoid (Mat r) := NormedAddGroup.toENormedAddMonoid

structure Track (A B : ℂ → Mat r) (a b : ℂ) where
  value : ℝ → Mat r
  err : ℝ → Mat r
  cont : ContinuousOn value (Icc 0 1)
  integrable : IntervalIntegrable err MeasureTheory.volume 0 1
  ode : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt value ((b-a) •
    (A (path a b t) * value t - value t * A (path a b t) + B (path a b t)) + err t) t

namespace Track

variable {a b : ℂ} (H : Track A B a b)

def errorIn (U : ℂ → Mat r) (t : ℝ) := pull (U (path a b t)) (H.err t)

private theorem along_path {C : ℂ → Mat r} {t : ℝ} {M : Mat r} (h : HasDerivAt C M (path a b t)) :
    HasDerivAt (fun s => C (path a b s)) ((b-a) • M) t :=
  (h.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq t (deriv_path a b t) rfl

theorem differential {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (h : Fundamental A U (path a b t)) :
    HasDerivAt (fun s => pull (U (path a b s)) (H.value s))
      (integrand U B a b t + H.errorIn U t) t := by
  have hj := along_path (inverse_derivative h.2 h.1)
  have hu := along_path h.2
  apply ((hj.fun_mul (H.ode t ht)).fun_mul hu).congr_deriv
  let z := path a b t
  change _ = (b-a) • ((U z)⁻¹ * B z * U z) + (U z)⁻¹ * H.err t * U z
  simp only [z,mul_assoc,neg_mul,mul_add,add_mul,mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,
    (U (path a b t)).mul_nonsing_inv (isUnit_iff_ne_zero.mpr h.1),mul_one,smul_add,smul_neg,smul_sub]
  abel

variable (hu : ∀ t ∈ Icc (0:ℝ) 1, Fundamental A U (path a b t))

include hu

theorem frame_continuous : ContinuousOn (fun s => U (path a b s)) (uIcc (0:ℝ) 1) := by
  rw [uIcc_of_le zero_le_one]
  exact fun s hs => (along_path (hu s hs).2).continuousAt.continuousWithinAt

theorem inverse_continuous : ContinuousOn (fun s => (U (path a b s))⁻¹) (uIcc (0:ℝ) 1) := by
  rw [uIcc_of_le zero_le_one]
  exact fun s hs => (along_path (inverse_derivative (hu s hs).2 (hu s hs).1)).continuousAt.continuousWithinAt

theorem error_integrable : IntervalIntegrable (H.errorIn U) MeasureTheory.volume 0 1 :=
  (H.integrable.continuousOn_mul (inverse_continuous hu)).mul_continuousOn (frame_continuous hu)

theorem defect (hb : ∀ s ∈ Icc (0:ℝ) 1, ContinuousAt B (path a b s)) :
    pull (U b) (H.value 1) - pull (U a) (H.value 0) - moment U B a b =
      ∫ t in (0:ℝ)..1, H.errorIn U t := by
  have hc : ContinuousOn (fun s => pull (U (path a b s)) (H.value s)) (Icc (0:ℝ) 1) :=
    (((inverse_continuous hu).mono Icc_subset_uIcc).mul H.cont).mul ((frame_continuous hu).mono Icc_subset_uIcc)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc
    (fun t ht => H.differential ht (hu t (Ioo_subset_Icc_self ht)))
    ((TraceEvidence.integrable hu hb).add (H.error_integrable hu))
  rw [intervalIntegral.integral_add (TraceEvidence.integrable hu hb) (H.error_integrable hu)] at he
  simpa [moment,path] using (sub_eq_iff_eq_add'.mpr he.symm)

end Track
end
end ZilberPink.Fuchsian.Infinitesimal.TraceEvidence
