import ZilberPink.DetectorOrbitBound
import ZilberPink.Adjoint
import ZilberPink.OrbitConstancy

/-!
# Differentiation of flags in a group orbit

At a polarized reference flag, a rational group containing the Hodge
torus has a balanced line detector. Transport around the orbit keeps
the detector balanced in the transported splitting. In an arbitrary
frame of the same filtration its negative weights vanish. This yields
a rank bound even if no regularity is known for the transporting
matrices. Conjugation identifies orbit ranks at all these flags.
-/

namespace ZilberPink.Coordinates

open Filter Tensor
open scoped Topology

variable {r d : ℕ} {a : Fin r → ℤ} {G : Set (Mat r)} {w : ℤ}
    {F : Vec d → Mat r} {B T : Mat r} {Q : Matrix (Fin r) (Fin r) ℚ}

theorem Tensor.LineDetector.balanced_of_torus (D : LineDetector G)
    (hB : Polarized w a Q B) (hT : hodgeTorus w a B ⊆ G) : Balanced w a B D.v := by
  apply (circle_fixed_iff w a hB.basis D.v).mp
  let A := fun t => rho D.m D.k (torusOperator w a B t)
  refine circle_fixes_line A _ ?_ ?_ ?_ ?_ D.ne D.integral.real ?_
  · simp only [A, torusOperator_one w a B hB.basis, rho_one]
  · intro t u _ _ _ _
    simp only [A, torusOperator_mul w a B hB.basis, rho_mul]
  · intro i j
    apply (rho_torusOperator_continuousOn _ _ w a B i j).mono
    exact fun t ht => (norm_one_iff_star_inv t).mpr ht
  · exact fun t _ _ => rho_real _ _ (torusOperator_conj hB t)
  · intro t ht _
    obtain ⟨_, c, _, hc⟩ := (D.detects _).mp (hT (torusOperator_mem w a B hB.basis ht))
    exact ⟨c, hc⟩

theorem Tensor.LineDetector.balanced_mul (D : LineDetector G) (hG : RationalGroup G)
    (hT : T ∈ G) (hv : Balanced w a B D.v) : Balanced w a (T * B) D.v := by
  obtain ⟨_, c, _, hc⟩ := (D.detects _).mp (hG.inv_mem hT)
  intro s hs
  rw [Matrix.mul_inv_rev, rho_mul, ← Matrix.mulVec_mulVec, hc, Matrix.mulVec_smul]
  simp only [Pi.smul_apply, hv s hs, smul_zero]

theorem rank_eq_finrank_lowerCoordinates (a : Fin r → ℤ) (hB : B.det ≠ 0)
    (U : Submodule ℂ (Mat r)) :
    Filtered.rank (parabolicSpace a B) U = (Module.finrank ℂ (U.map (lowerCoordinates a B)) : ℤ) := by
  have hk : (lowerCoordinates a B).ker = parabolicSpace a B := by
    ext X
    exact lowerCoordinates_eq_zero_iff a B X (isUnit_iff_ne_zero.mpr hB)
  have hh := Filtered.map_add_kernel (lowerCoordinates a B) U
  rw [hk] at hh
  unfold Filtered.rank
  omega

theorem RationalGroup.rank_mul (hG : RationalGroup G) (a : Fin r → ℤ)
    (hB : B.det ≠ 0) (hT : T ∈ G) :
    Filtered.rank (parabolicSpace a (T * B)) (lieSpace hG) =
      Filtered.rank (parabolicSpace a B) (lieSpace hG) := by
  have hdet : (T * B).det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero (hG.det_ne hT) hB
  have ht := isUnit_iff_ne_zero.mpr (hG.det_ne hT)
  have hl (X : Mat r) :
      lowerCoordinates a (T * B) X = lowerCoordinates a B (sandwich T⁻¹ T X) := by
    funext ij
    change ((T * B)⁻¹ * X * (T * B)) _ _ = (B⁻¹ * (T⁻¹ * X * T) * B) _ _
    rw [Matrix.mul_inv_rev]
    simp only [mul_assoc]
  have he : (lieSpace hG).map (lowerCoordinates a (T * B)) =
      (lieSpace hG).map (lowerCoordinates a B) := by
    apply le_antisymm
    · rintro _ ⟨X, hX, rfl⟩
      have hm : sandwich T⁻¹ T 1 = 1 := by
        change T⁻¹ * 1 * T = 1
        rw [mul_one, Matrix.nonsing_inv_mul _ ht]
      exact ⟨_, hG.sandwich_lie (hG.inv_mem hT) hT hm hX, (hl X).symm⟩
    · rintro _ ⟨X, hX, rfl⟩
      have hm : sandwich T T⁻¹ 1 = 1 := by
        change T * 1 * T⁻¹ = 1
        rw [mul_one, Matrix.mul_nonsing_inv _ ht]
      refine ⟨_, hG.sandwich_lie hT (hG.inv_mem hT) hm hX, ?_⟩
      rw [hl]
      change lowerCoordinates a B (T⁻¹ * (T * X * T⁻¹) * T) = _
      simp only [mul_assoc, Matrix.nonsing_inv_mul _ ht, mul_one,
        Matrix.nonsing_inv_mul_cancel_left _ _ ht]
  rw [rank_eq_finrank_lowerCoordinates a hdet, rank_eq_finrank_lowerCoordinates a hB, he]

/-- No regularity of the pointwise orbit witnesses is needed. -/
theorem rank_frameDerivative_le_of_orbit (hG : RationalGroup G)
    (hB : Polarized w a Q B) (hT : hodgeTorus w a B ⊆ G)
    (hF : ∀ i j, AnalyticAt ℂ (fun t => F t i j) 0) (hF₀ : (F 0).det ≠ 0)
    (ho : ∀ᶠ t in 𝓝 0, ∃ T ∈ G, ∀ p, step a (F t) p = step a (T * B) p) :
    Filtered.rank (parabolicSpace a (F 0)) (frameDerivative F).range ≤
      Filtered.rank (parabolicSpace a B) (lieSpace hG) := by
  obtain ⟨D⟩ := exists_lineDetector hG
  have hb := D.balanced_of_torus hB hT
  have hd (T : Mat r) (h : T ∈ G) : (T * B).det ≠ 0 := by
    rw [Matrix.det_mul]
    exact mul_ne_zero (hG.det_ne h) hB.basis
  have hv : ∀ᶠ t in 𝓝 0, ∀ s, weight w a s < 0 → (rho D.m D.k (F t)⁻¹).mulVec D.v s = 0 := by
    filter_upwards [ho, (analytic_det_frame hF).continuousAt.eventually_ne hF₀] with t ht hf
    obtain ⟨T, h, he⟩ := ht
    exact vanishing_below_of_step_le (hd T h) hf (fun p => (he p).ge)
      (fun s hs => D.balanced_mul hG h hb s hs.ne)
  obtain ⟨T, h, he⟩ := ho.self_of_nhds
  rw [parabolicSpace_eq_of_step_eq he, ← hG.rank_mul a hB.basis h]
  exact D.rank_frameDerivative_le hG (hd T h) hF hF₀ he (D.balanced_mul hG h hb) hv

namespace Variation

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n s : ℕ} {M : ProjectiveModel X n} (V : Variation M r) {Z : Subvariety X}
    {i x y : X} {S : Vec s → Mat r} {p : Vec d → Vec s} {Ψ : Vec d → Mat r}

/-- The moving-frame bound for a graph whose flags belong to the orbit
of one marked point of the source subvariety. -/
theorem flag_bound_of_orbit (hy : y ∈ V.patch i) (hz : y ∈ (Z : Set X))
    (hS : ∀ j k, AnalyticAt ℂ (fun t => S t j k) 0) (hS₀ : (S 0).det ≠ 0)
    (he : ∀ q, step V.label (S 0) q = step V.label (V.H i x) q)
    (hp : AnalyticAt ℂ p 0) (hp₀ : p 0 = 0)
    (hΨ : ∀ j k, AnalyticAt ℂ (fun t => Ψ t j k) 0) (hΨ₀ : Ψ 0 = 1)
    (ho : ∀ᶠ t in 𝓝 0, ∃ T ∈ V.markedGroup i y, ∀ q,
      step V.label ((Ψ t)⁻¹ * S (p t)) q = step V.label (T * V.H i y) q) :
    Filtered.rank (parabolicSpace V.label (V.H i x))
      (frameDerivative (fun t => (Ψ t)⁻¹ * S (p t))).range ≤ V.data.a Z := by
  let F := fun t => (Ψ t)⁻¹ * S (p t)
  have hF : ∀ j k, AnalyticAt ℂ (fun t => F t j k) 0 :=
    analytic_mul_frame (analytic_inverse_frame hΨ (by simp [hΨ₀]))
      (fun j k => (hS j k).comp_of_eq hp hp₀)
  have h₀ : F 0 = S 0 := by simp [F, hp₀, hΨ₀]
  have h := rank_frameDerivative_le_of_orbit (V.markedGroup_rational hy)
    (V.polarized i y hy) (torus_le_pointGroup _ _ _) hF (h₀.symm ▸ hS₀) ho
  rw [h₀, parabolicSpace_eq_of_step_eq he] at h
  have hy' := (V.domain_isGreatest Z).2 ⟨y, hz, rfl⟩
  rw [V.chart_orbitRank hy] at hy'
  exact h.trans hy'

end Variation
end ZilberPink.Coordinates
