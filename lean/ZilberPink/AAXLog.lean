import ZilberPink.AAXUniform
import ZilberPink.DetectorFormats

/-!
# One logarithm for all point groups of bounded character degree

The identity neighborhood is fixed before the group,
detector and frame are chosen.
-/

namespace ZilberPink.Coordinates.Tensor

open Filter NormedSpace
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

theorem exists_log_of_formats (r : ℕ) (F : Finset (ℕ × ℕ)) :
    ∃ K : Mat r → Mat r, AnalyticAt ℂ K 1 ∧ K 1 = 0 ∧
      (∀ᶠ X in 𝓝 (0 : Mat r), K (exp X) = X) ∧
      ∀ᶠ T in 𝓝 1, exp (K T) = T ∧ ∀ (G : Set (Mat r)) (hG : RationalGroup G) (D : LineDetector G),
        (D.m,D.k) ∈ F → (T ∈ G ↔ K T ∈ lieSpace hG) := by
  let I := ContinuousLinearEquiv.refl ℂ (Mat r)
  have hd : HasStrictFDerivAt exp I.toContinuousLinearMap 0 := by
    have he : fderiv ℂ exp 0 = I.toContinuousLinearMap := hasFDerivAt_exp_zero.fderiv
    rw [← he]
    exact (exp_analytic _).hasStrictFDerivAt
  let K := hd.localInverse exp I 0
  have ha : AnalyticAt ℂ K 1 := by
    rw [← exp_zero (𝔸 := Mat r)]
    exact (hd.toOpenPartialHomeomorph exp).analyticAt_symm' hd.mem_toOpenPartialHomeomorph_source
      (exp_analytic _) hd.hasFDerivAt.fderiv
  have h₀ : K 1 = 0 := by simpa only [exp_zero] using hd.localInverse_apply_image
  have ht : Tendsto K (𝓝 1) (𝓝 0) := h₀ ▸ ha.continuousAt.tendsto
  have he : ∀ᶠ T in 𝓝 1, exp (K T) = T := by simpa only [exp_zero] using hd.eventually_right_inverse
  refine ⟨K,ha,h₀,hd.eventually_left_inverse,?_⟩
  filter_upwards [he,ht.eventually (eventually_exp_iff_of_formats F)] with T he h
  rw [he] at h
  exact ⟨he,h⟩

theorem exists_pointGroup_log (r b : ℕ) :
    ∃ K : Mat r → Mat r, AnalyticAt ℂ K 1 ∧ K 1 = 0 ∧
      (∀ᶠ X in 𝓝 (0 : Mat r), K (exp X) = X) ∧
      ∀ᶠ T in 𝓝 1, exp (K T) = T ∧ ∀ (w : ℤ) (a : Fin r → ℤ), MatrixWords.characterDegree w a ≤ b →
        ∀ (B : Mat r) (hB : B.det ≠ 0),
          (T ∈ pointGroup w a B ↔ K T ∈ lieSpace (rational_pointGroup w a B hB)) := by
  obtain ⟨K,ha,h₀,hl,hr⟩ := exists_log_of_formats r (detectorFormats r b)
  refine ⟨K,ha,h₀,hl,hr.mono fun T h => ⟨h.1,fun w a hb B hB => ?_⟩⟩
  obtain ⟨D,hD⟩ := exists_detector_in_formats w a hb hB
  exact h.2 _ _ D hD

end
end ZilberPink.Coordinates.Tensor
