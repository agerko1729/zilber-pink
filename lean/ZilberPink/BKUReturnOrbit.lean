import ZilberPink.BKUReturnSlice

/-!
# Matching nearby flags under a rational change

The change need only fix the central flag and carry
the ambient group into itself by conjugation.
-/

namespace ZilberPink.Coordinates

open Set Filter LowerGauge ComplexGerms
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {r d : ℕ} {a : Fin r → ℤ} {B : Mat r} {G : Set (Mat r)}
    {F : Vec d → Mat r} {U : Set (Vec d)}

theorem RationalChange.orbitFlags_matching (e : RationalChange r) (hG : RationalGroup G)
    (he : MapsTo e.act G G) (hb : B.det ≠ 0)
    (hr : RegularAt (flagSlice a (orbitFrames a (realIdentityGroup G) B) (F 0)) 1 1)
    (hf : AnalyticAt ℂ F 0) (hs : ∀ᶠ t in 𝓝 0, F t ∈ orbitFrames a (realIdentityGroup G) B)
    (hfix : ∀ p, step a (e.l * F 0) p = step a (F 0) p)
    (hm : ∃ᶠ t in 𝓝 0, ¬ ∀ p, step a (e.l * F t) p = step a (F t) p) (hU : U ∈ 𝓝 0) :
    ∀ᶠ t in 𝓝 0, ∃ s ∈ U, ∀ p, step a (e.l * F t) p = step a (F s) p := by
  have hn : ∃ᶠ t in 𝓝 0, ¬ ∀ p, step a (F t) p = step a (F 0) p :=
    hm.mono fun _ h k => h (fun p => (step_mul_congr e.l (k p)).trans ((hfix p).trans (k p).symm))
  let C := e.l * F 0
  have hd : C.det ≠ 0 := by rw [Matrix.det_mul];exact mul_ne_zero e.det_left_ne_zero hs.self_of_nhds.1
  have hi := isUnit_iff_ne_zero.mpr hd
  have ht := e.maps_real_orbit_of_meeting hG hG he hb hs.self_of_nhds
    (mem_orbitFrames_of_step_eq hd hfix hs.self_of_nhds)
  let A := fun t => e.l * F t * C⁻¹ * F 0
  have h₀ : A 0 = F 0 := by
    change C * C⁻¹ * F 0 = F 0
    rw [C.mul_nonsing_inv hi,one_mul]
  have hmap : Continuous (fun X : Mat r => e.l * X * C⁻¹ * F 0) :=
    ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).matrix_mul continuous_const
  have hc : ContinuousAt A 0 := hmap.continuousAt.comp hf.continuousAt
  have ha (t : Vec d) (p : ℤ) : step a (A t) p = step a (e.l * F t) p := by
    change step a ((e.l * F t * C⁻¹) * F 0) p = _
    rw [step_mul_congr _ (hfix p).symm,show e.l * F 0 = C from rfl,mul_assoc,C.nonsing_inv_mul hi,mul_one]
  have hdet : ∀ᶠ t in 𝓝 0, (A t).det ≠ 0 := by
    have hd' : (A 0).det ≠ 0 := by rw [h₀];exact hs.self_of_nhds.1
    exact (continuous_id.matrix_det.continuousAt.comp hc).eventually_ne hd'
  have hlim : Tendsto A (𝓝 0) (𝓝 (F 0)) := by rw [←h₀]; exact hc
  filter_upwards [hs,hdet,hlim.eventually (orbitFlags_filled hr hf hs hn hU)] with t h₁ h₂ h₃
  obtain ⟨s,hs',hh⟩ := h₃ (mem_orbitFrames_of_step_eq h₂ (ha t) (ht h₁))
  exact ⟨s,hs',fun p => (ha t p).symm.trans (hh p)⟩

end
end ZilberPink.Coordinates
