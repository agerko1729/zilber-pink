import ZilberPink.MarkingSystem

/-!
# Connection matrix in a moving frame

Write the moving frame as a horizontal frame times the marking.
Differentiating the product expresses the marking form as the
covariant derivative of the moving frame in its own basis. The
same change of coordinates expresses the marked flag frame in
terms of the de Rham frames.
-/

namespace ZilberPink.Coordinates

open Filter
open scoped Topology

variable {r d : ℕ} {x : Vec d} {c Ψ σ S F : Vec d → Mat r} {Γ : Vec d → Fin d → Mat r}

theorem derivativeAt_mul (hc : ∀ i j, DifferentiableAt ℂ (fun t => c t i j) x)
    (hΨ : ∀ i j, DifferentiableAt ℂ (fun t => Ψ t i j) x) (v : Vec d) :
    derivativeAt (fun t => c t * Ψ t) x v =
      c x * derivativeAt Ψ x v + derivativeAt c x v * Ψ x := by
  ext i j
  change fderiv ℂ (fun t => ∑ k, c t i k * Ψ t k j) x v =
    (∑ k, c x i k * fderiv ℂ (fun t => Ψ t k j) x v) +
      ∑ k, fderiv ℂ (fun t => c t i k) x v * Ψ x k j
  rw [← Finset.sum_add_distrib, fderiv_fun_sum (fun k _ => (hc i k).fun_mul (hΨ k j)),
    ContinuousLinearMap.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [fderiv_fun_mul (hc i k) (hΨ k j)]
  simp [mul_comm]

theorem derivativeAt_congr (h : c =ᶠ[𝓝 x] Ψ) : derivativeAt c x = derivativeAt Ψ x := by
  apply LinearMap.ext
  intro v
  ext i j
  have he : (fun t => c t i j) =ᶠ[𝓝 x] fun t => Ψ t i j :=
    h.mono fun _ ht => congrArg (fun T => T i j) ht
  exact DFunLike.congr_fun he.fderiv_eq v

/-- Cancel a common invertible factor in the two frame matrices. -/
theorem inverse_mul_frame_of_factor {c Ψ σ S F : Mat r}
    (hc : c.det ≠ 0) (hσ : c * Ψ = σ) (hF : c * S = F) : Ψ⁻¹ * S = σ⁻¹ * F := by
  rw [← hσ, ← hF, Matrix.mul_inv_rev, mul_assoc,
    Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr hc)]

private theorem eventually_det_ne {A : Vec d → Mat r}
    (ha : ∀ i j, AnalyticAt ℂ (fun t => A t i j) x) (hx : (A x).det ≠ 0) :
    ∀ᶠ t in 𝓝 x, (A t).det ≠ 0 := by
  have hc : ContinuousAt A x :=
    continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => (ha i j).continuousAt
  have h : Continuous (fun T : Mat r => T.det) := continuous_id.matrix_det
  exact (h.continuousAt.comp hc).eventually_ne hx

theorem inverse_mul_frame_of_horizontal (hc : ∀ i j, AnalyticAt ℂ (fun t => c t i j) x)
    (hc₀ : (c x).det ≠ 0) (he : ∀ᶠ t in 𝓝 x, c t * Ψ t = σ t)
    (hf : ∀ᶠ t in 𝓝 x, c t * S t = F t) :
    ∀ᶠ t in 𝓝 x, (Ψ t)⁻¹ * S t = (σ t)⁻¹ * F t := by
  filter_upwards [eventually_det_ne hc hc₀, he, hf] with t ht h₁ h₂
  exact inverse_mul_frame_of_factor ht h₁ h₂

/-- At a single point the formula holds in any direction with
the horizontal equation for that direction. -/
theorem markingForm_horizontal (hc : ∀ i j, DifferentiableAt ℂ (fun t => c t i j) x)
    (hΨ : ∀ i j, DifferentiableAt ℂ (fun t => Ψ t i j) x) (hc₀ : (c x).det ≠ 0)
    (he : ∀ᶠ t in 𝓝 x, c t * Ψ t = σ t) {v : Vec d} {A : Mat r}
    (hh : derivativeAt c x v = -(A * c x)) :
    (Ψ x)⁻¹ * derivativeAt Ψ x v = (σ x)⁻¹ * (derivativeAt σ x v + A * σ x) := by
  apply inverse_mul_frame_of_factor hc₀ he.self_of_nhds
  have hd := derivativeAt_congr (show (fun t => c t * Ψ t) =ᶠ[𝓝 x] σ from he)
  rw [← hd, derivativeAt_mul hc hΨ, hh, neg_mul, mul_assoc, he.self_of_nhds]
  abel

/-- In the moving frame the connection form is the marking form.
Only the horizontal frame needs a separate invertibility check. -/
theorem markingMatrix_horizontal (hc : ∀ i j, AnalyticAt ℂ (fun t => c t i j) x)
    (hΨ : ∀ i j, AnalyticAt ℂ (fun t => Ψ t i j) x) (hc₀ : (c x).det ≠ 0)
    (he : ∀ᶠ t in 𝓝 x, c t * Ψ t = σ t)
    (hhor : ∀ᶠ t in 𝓝 x, ∀ j, derivativeAt c t (Pi.single j 1) = -(Γ t j * c t)) :
    ∀ᶠ t in 𝓝 x, ∀ ij j, markingMatrix Ψ t ij j =
      ((σ t)⁻¹ * (derivativeAt σ t (Pi.single j 1) + Γ t j * σ t)) ij.1 ij.2 := by
  have hd (A : Vec d → Mat r) (ha : ∀ i j, AnalyticAt ℂ (fun t => A t i j) x) :
      ∀ᶠ t in 𝓝 x, ∀ i j, DifferentiableAt ℂ (fun u => A u i j) t :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      (ha i j).eventually_analyticAt.mono fun _ h => h.differentiableAt
  have he' : (fun t => c t * Ψ t) =ᶠ[𝓝 x] σ := he
  filter_upwards [hd c hc, hd Ψ hΨ, eventually_det_ne hc hc₀, he'.eventuallyEq_nhds, hhor]
    with t hct hΨt ht hst hht ij j
  rw [markingMatrix, LinearMap.toMatrix'_apply]
  exact congrArg (fun T : Mat r => T ij.1 ij.2) (markingForm_horizontal hct hΨt ht hst (hht j))

end ZilberPink.Coordinates
