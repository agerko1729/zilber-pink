import ZilberPink.ACDEstimates
import ZilberPink.ACDGrading

/-!
# Diagonal rescaling supplies the operator estimates

Positive, nonnegative and unrestricted components have the
three norm bounds used in the sector argument.
-/

namespace ZilberPink.Coordinates.Variation.LogFrameAt.WeightData

open Filter Tensor WeightDescent
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n r m k : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {l : Filter X} {D : V.LogFrameAt l} (B : D.WeightData m k)
    {T : X → Mat r} {ι : Type} [Fintype ι]

theorem rescalingBounds_of_grading (P : ι → Space (Word r m k) →ₗ[ℂ] Space (Word r m k)) (a : ι → ℤ)
    (hsum : ∀ u, ∑ i, P i u = u) (hp : ∀ i, a i < 1 → ∀ u, B.high (P i u) = 0)
    (hn : ∀ i, a i < 0 → ∀ u, B.model.J 0 (P i u) = 0)
    (h : ∀ᶠ x in l, ∀ u i, P i ((rho m k (T x)).mulVec u) = (Real.sqrt (D.L x).im)^a i • P i u) :
    B.RescalingBounds T := by
  obtain ⟨C,hC,hp⟩ := grading_estimate P a hsum B.high 1 hp
  obtain ⟨C',hC',hn⟩ := grading_estimate P a hsum (B.model.J 0) 0 hn
  obtain ⟨K,j,hK,hj⟩ := grading_full P a hsum
  let A := max (C^2) (max C' K)
  have hA : 0 ≤ A := (sq_nonneg _).trans (le_max_left _ _)
  have hc : C^2 ≤ A := le_max_left _ _
  have hc' : C' ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have hk : K ≤ A := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨A,j,hA,?_⟩
  filter_upwards [h,B.height.eventually (eventually_ge_atTop 1)] with x hx hy u
  let s := Real.sqrt (D.L x).im
  let v := (rho m k (T x)).mulVec u
  have hs : 1 ≤ s := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hy
  have he : s^2 = (D.L x).im := Real.sq_sqrt (zero_le_one.trans hy)
  have hs' : s ≤ 1+‖D.L x‖ := by
    have ht := Complex.im_le_norm (D.L x)
    nlinarith only [he,ht,sq_nonneg (s-1)]
  have h₁ := hp s hs u v (hx u)
  have h₂ := hn s hs u v (hx u)
  have h₃ := hj s hs u v (hx u)
  rw [zpow_one] at h₁
  rw [zpow_zero,one_mul] at h₂
  have h₁' := pow_le_pow_left₀ (mul_nonneg (zero_le_one.trans hs) (norm_nonneg _)) h₁ 2
  rw [mul_pow,mul_pow,he] at h₁'
  exact ⟨h₁'.trans (mul_le_mul_of_nonneg_right hc (sq_nonneg _)),
    h₂.trans (mul_le_mul_of_nonneg_right hc' (norm_nonneg _)),
    h₃.trans (mul_le_mul_of_nonneg_right (mul_le_mul hk (pow_le_pow_left₀ (zero_le_one.trans hs) hs' j)
      (pow_nonneg (zero_le_one.trans hs) _) hA) (norm_nonneg _))⟩

end ZilberPink.Coordinates.Variation.LogFrameAt.WeightData
