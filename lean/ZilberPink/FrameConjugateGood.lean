import ZilberPink.FrameConjugateModel
import ZilberPink.FrameConjugateRegularity
import ZilberPink.RiemannMomentGrowth

namespace ZilberPink.FrameConjugate

open Set Function Filter
open scoped Topology
noncomputable section

open RiemannCover ArithmeticFrame Polynomial
variable {P Q : Finset ℂ} {n : ℕ} {M : Model P n} {N : Model Q n} {σ : ℂ ≃+* ℂ}
    (c : M.Conjugate σ N) {h : M.IsArithmetic} {f : M.Ω → ℂ}

theorem grows (hf : M.S.Controlled f) : Grows (fun x : N.Ω => (N.π x).val) (scalar c f) := by
  obtain ⟨p,hp,he⟩ := M.S.monic_equation hf
  refine Moments.monic_grows (hp.map (mapRingHom σ.toRingHom)) fun y => ?_
  obtain ⟨x,rfl⟩ := c.equiv.surjective y
  change (p.map (mapRingHom σ.toRingHom)).eval₂ (evalRingHom (N.π (c.map x)).val) (scalar c f (c.map x)) = 0
  rw [c.proj,scalar_map,eval₂_map]
  have hu : (evalRingHom (σ (M.π x).val)).comp (mapRingHom σ.toRingHom) =
      σ.toRingHom.comp (evalRingHom (M.π x).val) := by ext <;> simp
  rw [hu]
  have hv : eval₂RingHom (σ.toRingHom.comp (evalRingHom (M.π x).val)) (σ (f x)) =
      σ.toRingHom.comp (eval₂RingHom (evalRingHom (M.π x).val) (f x)) := by ext <;> simp
  change eval₂RingHom _ _ p = 0
  rw [hv]
  exact (map_eq_zero σ).mpr (he x)

/-- A monic equation gives polynomial growth on the conjugate model.
Local rational formulas give holomorphy there. -/
theorem good (hf : Good h f) : Good (arithmetic c h) (scalar c f) := by
  have hr := regular c hf.regular
  exact ⟨⟨hr.analytic_chart (arithmetic c h),grows c hf.controlled⟩,hr.action (arithmetic c h)⟩

end
end ZilberPink.FrameConjugate
