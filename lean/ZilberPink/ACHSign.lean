import ZilberPink.ACHNormal
import ZilberPink.ACHJet
import ZilberPink.ACHLower

/-!
# Polarized sign for the normalized holomorphic tensor frame
-/

namespace ZilberPink.Coordinates.HodgeMinors

open Matrix Plucker Filter PuncturedLine
open scoped Topology Matrix.Norms.Elementwise

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
  {H : ℂ → Mat r} {x : ℂ}

theorem exists_weight_frame (h : ∀ᶠ t in 𝓝 x, HorizontalAt w a Q H t) :
    ∃ F : ℂ → Mat r, AnalyticAt ℂ F x ∧ F x = H x ∧
      (∀ᶠ t in 𝓝 x, (F t).det ≠ 0 ∧ ∀ p, step a (F t) p = step a (H t) p) ∧
      ∀ (k : ℕ) (L : ℤ) (v : Rows r k → ℂ), OnLevel a L v →
        IsLocalMax (fun t => value w Q L ((power k (F t)).mulVec v)) x := by
  obtain ⟨R,hR,h₀,he⟩ := exists_normal h
  have hp := h.self_of_nhds.1
  let F := fun t => H x * R t
  refine ⟨F,analytic_left _ hR,by simp [F,h₀],?_,fun k L v hv => ?_⟩
  · filter_upwards [he] with t ht
    exact ⟨by unfold F; rw [det_mul]; exact mul_ne_zero hp.basis ht.1,ht.2.2.1⟩
  let f := fun t => (power k (R t)).mulVec v
  let A := fun t => power k (R t)⁻¹
  have hf : AnalyticAt ℂ f x := analytic_act hR v
  have hf₀ : f x = v := by simp [f,h₀]
  have hA : ContinuousAt A x := by
    have hu : ContinuousAt (fun B : Mat r => B⁻¹) (R x) := by
      apply continuousAt_matrix_inv
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ he.self_of_nhds.1
    have hc : Continuous (power (I := Fin r) k) := by unfold power; fun_prop
    exact hc.continuousAt.comp (hu.comp hR.continuousAt)
  have hA₀ : A x = 1 := by simp [A,h₀]
  have hl : ∀ᶠ t in 𝓝 x, ∀ s, L ≤ level a s → f t s = f x s := by
    filter_upwards [he] with t ht s hs
    rw [hf₀]
    exact act_lower ht.2.1 hv s hs
  have hd : ∀ᶠ t in 𝓝 x, ∀ s, level a s < L-1 → (A t).mulVec (deriv f t) s = 0 := by
    filter_upwards [he,hR.eventually_analyticAt,hf.eventually_analyticAt] with t ht hr hf' s hs
    let T : (Rows r k → ℂ) →L[ℂ] ℂ :=
      (ContinuousLinearMap.proj s).comp (A t).mulVecLin.toContinuousLinearMap
    have hh := (T.hasFDerivAt.comp_hasDerivAt t hf'.differentiableAt.hasDerivAt).deriv
    have hc : T ∘ f = fun z => (power k ((R t)⁻¹ * R z)).mulVec v s := by
      ext z
      change (power k (R t)⁻¹).mulVec ((power k (R z)).mulVec v) s = _
      rw [mulVec_mulVec,power_mul]
    rw [hc] at hh
    exact hh.symm.trans (first_act (analytic_left _ hr) (nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ht.1))
      ht.2.2.2 hv s hs)
  simpa only [F,power_mul,← mulVec_mulVec] using weight_localMax hp hf hA hA₀ (hf₀.symm ▸ hv) hl hd

end ZilberPink.Coordinates.HodgeMinors
