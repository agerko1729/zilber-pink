import ZilberPink.PeriodRank

/-!
# Normalized horizontal frames and independent orbit directions

Changing the frame by a constant filtration-preserving matrix lets
us prescribe the splitting frame at the origin. If the derivatives
lift modulo the flag stabilizer to arc tangents, an immersed plot
supplies independent orbit directions.
-/

namespace ZilberPink.Coordinates

open Matrix
open scoped Topology

variable {r k : ℕ} {a : Fin r → ℤ} {E F H : Vec k → Mat r}

private theorem tangent_mul_const (hF : ∀ i j, AnalyticAt ℂ (fun t => F t i j) 0)
    (C : Mat r) (v : Vec k) :
    tangent (fun t => F t * C) v = tangent F v * C := by
  ext i j
  simp only [tangent, Matrix.mul_apply]
  rw [fderiv_fun_sum (fun l _ => (hF i l).differentiableAt.mul_const (C l j)),
    ContinuousLinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro l _
  rw [fderiv_mul_const (hF i l).differentiableAt]
  simp [mul_comm]

private theorem step_mul (L B : Mat r) (p : ℤ) :
    step a (L * B) p = L.mulVec '' step a B p := by
  ext v
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨_, ⟨u, hu, rfl⟩, mulVec_mulVec ..⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨u, hu, (mulVec_mulVec ..).symm⟩

/-- The splitting frame at the origin extends to a horizontal frame
with the same flag derivative kernel. -/
theorem HorizontalFrame.normalized (hF : HorizontalFrame a H F) (h0 : (H 0).det ≠ 0) :
    ∃ E : Vec k → Mat r, E 0 = H 0 ∧ HorizontalFrame a H E ∧
      flagKernel a E = flagKernel a F := by
  let C := (F 0)⁻¹ * H 0
  let E := fun t => F t * C
  have h := hF.flags.self_of_nhds
  have hu := isUnit_iff_ne_zero.mpr h.1
  have he0 : E 0 = H 0 := by
    simp only [E, C, ← mul_assoc, mul_nonsing_inv _ hu, one_mul]
  have hc : C.det ≠ 0 := by
    rw [← he0, show E 0 = F 0 * C from rfl, det_mul] at h0
    exact (mul_ne_zero_iff.mp h0).2
  have hcij (i j : Fin r) (hij : a i < a j) : C i j = 0 := by
    have hm := column_mem_step a (H 0) j
    rw [← h.2] at hm
    exact (mem_step_iff a (F 0) hu _ _).1 hm i hij.not_ge
  have he : HorizontalFrame a H E := by
    refine ⟨?_, ?_, ?_⟩
    · intro i j
      simp only [E, Matrix.mul_apply]
      exact Finset.analyticAt_fun_sum _ fun l _ => (hF.analytic i l).fun_mul analyticAt_const
    · filter_upwards [hF.flags] with t ht
      refine ⟨?_, fun p => ?_⟩
      · rw [show E t = F t * C from rfl, det_mul]
        exact mul_ne_zero ht.1 hc
      · change step a (F t * ((F 0)⁻¹ * H 0)) p = _
        rw [← mul_assoc, step_mul, ← h.2 p, ← step_mul, mul_assoc, nonsing_inv_mul _ hu,
          mul_one, ht.2]
    · intro v j
      rw [he0, ← h.2, show tangent E v = tangent F v * C from tangent_mul_const hF.analytic C v]
      apply (mem_step_iff a (F 0) hu _ _).2
      intro i hi
      change ((F 0)⁻¹ * (tangent F v * C)) i j = 0
      rw [← mul_assoc, Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro l _
      by_cases hl : a l < a j
      · rw [hcij l j hl, mul_zero]
      · have hz : ((F 0)⁻¹ * tangent F v) i l = 0 :=
          (mem_step_iff a (F 0) hu _ _).1 (hF.horizontal v l) i (by omega)
        rw [hz, zero_mul]
  exact ⟨E, he0, he, he.flagKernel_eq hF⟩

/-- The tangent endomorphism in the ambient marking represents the
flag derivative modulo the parabolic. -/
theorem lowerCoordinates_tangent (hE : (E 0).det ≠ 0) (v : Vec k) :
    lowerCoordinates a (E 0) (tangent E v * (E 0)⁻¹) = flagDerivative a E v := by
  funext ij
  change ((E 0)⁻¹ * (tangent E v * (E 0)⁻¹) * E 0) _ _ = ((E 0)⁻¹ * tangent E v) _ _
  simp only [mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hE), mul_one]

/-- Only the projected tangent map has to be linear. The lifts in the
arc tangent set may be chosen independently on the basis vectors. -/
theorem independentMod_of_flagKernel {G : Set (Mat r)}
    (hE : (E 0).det ≠ 0) (hk : flagKernel a E ⊆ {0})
    (hlie : ∀ v : Vec k, ∃ X ∈ lie G,
      X - (2 : ℂ) • (tangent E v * (E 0)⁻¹) ∈ parabolic a (E 0)) :
    independentMod k (lie G) (parabolic a (E 0)) := by
  let b := Pi.basisFun ℂ (Fin k)
  let D := (2 : ℂ) • flagDerivative a E
  have hinj : D.ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    change (2 : ℂ) • flagDerivative a E v = 0 at hv
    exact hk ((flagDerivative_eq_zero_iff hE v).1 ((smul_eq_zero.mp hv).resolve_left two_ne_zero))
  choose X hX hP using fun i => hlie (b i)
  have hu := isUnit_iff_ne_zero.mpr hE
  have he (i : Fin k) : lowerCoordinates a (E 0) (X i) = D (b i) := by
    have h := (lowerCoordinates_eq_zero_iff a (E 0) _ hu).2 (hP i)
    rw [map_sub, map_smul, lowerCoordinates_tangent hE, sub_eq_zero] at h
    exact h
  refine ⟨X, hX, ?_⟩
  intro c hc
  have hh := (lowerCoordinates_eq_zero_iff a (E 0) _ hu).2 hc
  simp only [map_sum, map_smul, he] at hh
  exact funext (Fintype.linearIndependent_iff.mp (b.linearIndependent.map' D hinj) c hh)

end ZilberPink.Coordinates
