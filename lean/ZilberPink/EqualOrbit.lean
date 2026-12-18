import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.CauchyIntegral
import ZilberPink.OrbitConstancy
import ZilberPink.TorusReal

/-!
# Opposite weights at equal orbit rank

For nested rational groups containing a Hodge torus, equality of
the filtered ranks forces equality of the negative parts of their
Lie algebras. Complex conjugation preserves the holomorphic arc
tangents and takes the negative projection to the positive one.
Thus the smaller Lie algebra contains every off-diagonal Hodge
block direction of the larger Lie algebra.
-/

namespace ZilberPink.Coordinates

open Filter Module
open scoped Topology

variable {r : ℕ} {H G : Set (Mat r)}

/-- Reflect the complex parameter as well as the matrix entries. -/
theorem RationalGroup.conj_mem_lie (hG : RationalGroup G) {X : Mat r} (hx : X ∈ lie G) :
    X.map (starRingEnd ℂ) ∈ lie G := by
  obtain ⟨f, hf0, hfm, hf⟩ := hx
  let σ := starRingEnd ℂ
  have ht : Tendsto σ (𝓝 0) (𝓝 0) := by
    simpa [σ] using Complex.continuous_conj.tendsto 0
  refine ⟨fun z => (f (σ z)).map σ, by simp [hf0, σ], ?_, ?_⟩
  · exact (ht.eventually hfm).mono fun _ hz => hG.conj_mem hz
  · intro i j
    let g := fun z => f z i j
    change AnalyticAt ℂ (σ ∘ g ∘ σ) 0 ∧ deriv (σ ∘ g ∘ σ) 0 = σ (X i j)
    constructor
    · apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
      filter_upwards [ht.eventually (hf i j).1.eventually_analyticAt] with z hz
      exact differentiableAt_conj_conj_iff.mpr hz.differentiableAt
    · have hd := (hf i j).1.differentiableAt.hasDerivAt.conj_conj.deriv
      simpa only [map_zero, (hf i j).2] using hd

variable (w : ℤ) {a : Fin r → ℤ} (B : Mat r) (W : Weights a)

private theorem Weights.positive_cutoff (i j : Fin r) :
    ∑ k, star (W.c k) * (W.z k / star (W.z k)) ^ (a i - a j) =
      if a j < a i then 1 else 0 := by
  have hz (z : ℂ) : star ((z / star z) ^ (a j - a i)) = (z / star z) ^ (a i - a j) := by
    rw [star_zpow₀, star_div₀, star_star, ← inv_div, inv_zpow, ← zpow_neg, neg_sub]
  have h := congrArg (starRingEnd ℂ) (W.cutoff j i)
  simpa only [map_sum, map_mul, starRingEnd_apply, hz, apply_ite, star_one, star_zero] using h

/-- Project onto the filtration-raising pieces. -/
noncomputable def positive : Mat r →ₗ[ℂ] Mat r :=
  ∑ k, star (W.c k) • adjointAction w a B (W.z k)

theorem positive_apply (T : Mat r) :
    positive w B W T = ∑ k, star (W.c k) • adjointAction w a B (W.z k) T := by
  simp [positive]

theorem positive_entry (hu : IsUnit B.det) (T : Mat r) (i j : Fin r) :
    sandwich B⁻¹ B (positive w B W T) i j =
      if a j < a i then sandwich B⁻¹ B T i j else 0 := by
  rw [positive_apply, map_sum]
  simp only [map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    adjoint_entry w a B hu (W.valid _), ← mul_assoc, ← Finset.sum_mul, W.positive_cutoff,
    ite_mul, one_mul, zero_mul]

variable {w B} {Q : Matrix (Fin r) (Fin r) ℚ}

/-- The torus operators are real in a polarized Hodge structure.
Conjugating the interpolation coefficients reverses the weights. -/
theorem positive_eq_conj (hB : Polarized w a Q B) (X : Mat r) :
    positive w B W X = (negative w B W (X.map (starRingEnd ℂ))).map (starRingEnd ℂ) := by
  have hc : (X.map (starRingEnd ℂ)).map (starRingEnd ℂ) = X := by ext; simp
  have ha (z : ℂ) :
      (adjointAction w a B z (X.map (starRingEnd ℂ))).map (starRingEnd ℂ) =
        adjointAction w a B z X := by
    change (torusOperator w a B z * X.map (starRingEnd ℂ) *
      torusOperator w a B z⁻¹).map (starRingEnd ℂ) = _
    rw [Matrix.map_mul, Matrix.map_mul, hc, torusOperator_conj hB, torusOperator_conj hB]
    rfl
  rw [positive_apply, negative_apply]
  ext i j
  simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [← ha (W.z k)]
  rfl

theorem positive_mem (hB : B.det ≠ 0) (hH : RationalGroup H) (hT : hodgeTorus w a B ⊆ H)
    {X : Mat r} (hx : X ∈ lieSpace hH) : positive w B W X ∈ lieSpace hH := by
  rw [positive_apply]
  apply Submodule.sum_mem
  intro k _
  apply Submodule.smul_mem
  exact hH.sandwich_lie (hT (torusOperator_mem w a B hB (W.valid k)))
    (hT (torusOperator_mem w a B hB (inv_ne_zero (W.valid k))))
    (adjoint_one w a B (isUnit_iff_ne_zero.mpr hB) (W.valid k)) hx

theorem negative_add_positive (hB : B.det ≠ 0) {X : Mat r}
    (hz : ∀ i j, a i = a j → (B⁻¹ * X * B) i j = 0) :
    negative w B W X + positive w B W X = X := by
  have hu := isUnit_iff_ne_zero.mpr hB
  apply sandwich_inj hu
  rw [map_add]
  ext i j
  rw [Matrix.add_apply, negative_entry w B W hu, positive_entry w B W hu]
  rcases lt_trichotomy (a i) (a j) with h | h | h
  · rw [if_pos h, if_neg h.not_gt, add_zero]
  · rw [h, if_neg (lt_irrefl _), zero_add]
    exact (hz i j h).symm
  · rw [if_neg h.not_gt, if_pos h, zero_add]

variable (hH : RationalGroup H) (hG : RationalGroup G) (hHG : H ⊆ G)
  (hT : hodgeTorus w a B ⊆ H)
  (he : Filtered.rank (parabolicSpace a B) (lieSpace hH) =
    Filtered.rank (parabolicSpace a B) (lieSpace hG))

include hHG he in
/-- The kernel is the parabolic, so the rank equality identifies
the nested images of the negative projection. -/
theorem negative_map_eq_of_equal_orbit (hB : B.det ≠ 0) :
    (lieSpace hH).map (negative w B W) = (lieSpace hG).map (negative w B W) := by
  apply Submodule.eq_of_le_of_finrank_eq (Submodule.map_mono (lieSpace_mono hH hG hHG))
  have h₁ := Filtered.map_add_kernel (negative w B W) (lieSpace hH)
  have h₂ := Filtered.map_add_kernel (negative w B W) (lieSpace hG)
  rw [negative_ker W hB] at h₁ h₂
  unfold Filtered.rank at he
  omega

include hHG hT he in
theorem negative_mem_of_equal_orbit (hB : B.det ≠ 0) {X : Mat r} (hx : X ∈ lie G) :
    negative w B W X ∈ lie H := by
  have h : negative w B W X ∈ (lieSpace hH).map (negative w B W) := by
    rw [negative_map_eq_of_equal_orbit W hH hG hHG he hB]
    exact ⟨X, hx, rfl⟩
  obtain ⟨Y, hY, heq⟩ := h
  rw [← heq]
  exact negative_mem W hB hH hT hY

include hHG hT he in
theorem positive_mem_of_equal_orbit (hB : Polarized w a Q B) {X : Mat r} (hx : X ∈ lie G) :
    positive w B W X ∈ lie H := by
  rw [positive_eq_conj W hB]
  exact hH.conj_mem_lie (negative_mem_of_equal_orbit W hH hG hHG hT he hB.basis
    (hG.conj_mem_lie hx))

/-- Every direction with zero diagonal Hodge blocks in the larger
Lie algebra belongs to the smaller one. -/
theorem offBlock_mem_of_equal_orbit (hB : Polarized w a Q B)
    (hH : RationalGroup H) (hG : RationalGroup G) (hHG : H ⊆ G) (hT : hodgeTorus w a B ⊆ H)
    (he : Filtered.rank (parabolicSpace a B) (lieSpace hH) =
      Filtered.rank (parabolicSpace a B) (lieSpace hG)) {X : Mat r} (hx : X ∈ lie G)
    (hz : ∀ i j, a i = a j → (B⁻¹ * X * B) i j = 0) : X ∈ lie H := by
  obtain ⟨W⟩ := exists_weights a
  rw [← negative_add_positive (w := w) W hB.basis hz]
  exact hH.add_mem_lie (negative_mem_of_equal_orbit W hH hG hHG hT he hB.basis hx)
    (positive_mem_of_equal_orbit W hH hG hHG hT he hB hx)

end ZilberPink.Coordinates
