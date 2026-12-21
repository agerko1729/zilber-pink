import ZilberPink.BKUTransferTangent

/-!
# Two filtered maps in adapted de Rham frames
-/

namespace ZilberPink.CurveMatch

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates Fuchsian
open scoped Matrix.Norms.Frobenius
variable {r n : ℕ} {P Q : Finset ℂ} {A : ℂ → Mat r} {B : ℂ → Mat n}

open AffineLine PlaneVariation DiskFlow Retract
variable {V : Variation (model P) r} {W : Variation (model Q) n}
    {U : Realization V A} {Z : Realization W B} {x : Space P} {y : Space Q}
    {i : Fin n} {j : Fin r} {g : ℂ → ℂ} {L : Rect n r} {R : Rect r n}
    (hu : FlatForm.Adapted U (fun _ => 1)) (hz : FlatForm.Adapted Z (fun _ => 1))

theorem normalize {a : Fin r → ℤ} {b : Fin n → ℤ} (M : Mat r) (N : Mat n) (hn : N.det ≠ 0)
    (h : ∀ p, L.mulVec '' step a (M⁻¹ * 1) p ⊆ step b (N⁻¹ * 1) p) : Respects a b (N * L * M⁻¹) := by
  apply respects_iff.mpr
  rintro p _ ⟨v,hv,rfl⟩
  have hm : (M⁻¹).mulVec v ∈ step a (M⁻¹ * 1) p := by
    rw [show step a (M⁻¹ * 1) p = (M⁻¹).mulVec '' step a 1 p from columnSpace_mul ..]
    exact ⟨v,hv,rfl⟩
  have hh := h p ⟨_,hm,rfl⟩
  rw [show step b (N⁻¹ * 1) p = (N⁻¹).mulVec '' step b 1 p from columnSpace_mul ..] at hh
  obtain ⟨w,hw,he⟩ := hh
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,←he,Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hn),Matrix.one_mulVec]
  exact hw

include hu hz in
theorem transfer_frames (hg : AnalyticAt ℂ g (coord y)) (he : g (coord y) = coord x)
    (hh : ∀ᶠ t in 𝓝 (coord y), ∀ p : ℤ,
      (L.mulVec '' step V.label (V.H x (line P (g t))) p ⊆ step W.label (W.H y (line Q t)) p) ∧
      (R.mulVec '' step W.label (W.H y (line Q t)) p ⊆ step V.label (V.H x (line P (g t))) p)) :
    ∃ u : ℂ → ℂ, AnalyticAt ℂ u 0 ∧ u 0 = coord x ∧ ∀ᶠ t in 𝓝 0,
      Respects V.label W.label (frame (U.C x) (Z.C y) (u t) (coord y+t) L) ∧
      Respects W.label V.label (frame (Z.C y) (U.C x) (coord y+t) (u t) R) := by
  let u := fun t => g (coord y+t)
  have ha : AnalyticAt ℂ u 0 := hg.comp_of_eq (analyticAt_const.add analyticAt_id) (add_zero _)
  have ht : Tendsto (fun t : ℂ => coord y+t) (𝓝 0) (𝓝 (coord y)) := by
    simpa only [add_zero] using ((hasDerivAt_id' 0).const_add (coord y)).continuousAt.tendsto
  refine ⟨u,ha,by simp only [u,add_zero,he],?_⟩
  have hk : Tendsto g (𝓝 (coord y)) (𝓝 (coord x)) := he ▸ hg.continuousAt.tendsto
  refine ht.eventually (p:=fun t => Respects V.label W.label (frame (U.C x) (Z.C y) (g t) t L) ∧
    Respects W.label V.label (frame (Z.C y) (U.C x) t (g t) R)) ?_
  filter_upwards [hk.eventually (hu.flat_steps x),hz.flat_steps y,hh,hk.eventually (U.equation_near x),
    Z.equation_near y] with t h₁ h₂ h' hU hZ
  simp only [←h₁.2,←h₂.2,FlatForm.flat] at h'
  exact ⟨normalize _ _ hZ.1 (fun p => (h' p).1),normalize _ _ hU.1 (fun p => (h' p).2)⟩

end
end ZilberPink.CurveMatch
