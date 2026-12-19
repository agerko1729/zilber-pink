import ZilberPink.YDWeight

/-!
# The weak product rule for a nonnegative divergence measure

The new measure has an absolutely continuous term. Its
density is the directional derivative of the multiplier,
assumed nonnegative almost everywhere.
-/

namespace ZilberPink.Energy.Weak

open Set Filter MeasureTheory Function
open scoped ContDiff

noncomputable section

variable {U : Set ℂ} {H G : ℂ → ℂ} {μ : Measure ℂ} {α p : ℂ → ℝ}

theorem Divergence.product (h : Divergence U H μ) (hU : IsOpen U)
    (hm : Measurable α) (hl : LocallyLipschitzOn U α) (hn : ∀ x ∈ U, 0 ≤ α x)
    (hG : Measurable G) (hp : Measurable p)
    (he : ∀ B, IsCompact B → B ⊆ U → ∀ᵐ x ∂volume.restrict B,
      G x = α x • H x ∧ fderiv ℝ α x (H x) = p x ∧ 0 ≤ p x) :
    Divergence U G (weighted μ α + weighted volume p) := by
  have ha (B : Set ℂ) (hB : IsCompact B) (hu : B ⊆ U) : ∀ᵐ x ∂μ.restrict B, 0 ≤ α x :=
    (ae_restrict_mem hB.isClosed.measurableSet).mono fun x hx => hn x (hu hx)
  have hi (B : Set ℂ) (hB : IsCompact B) (hu : B ⊆ U) : IntegrableOn p B :=
    (integrable_pair hU hB hu h.measurable (h.integrable B hB hu) hl).congr
      ((he B hB hu).mono fun _ hx => hx.2.1)
  have hf (B : Set ℂ) (hB : IsCompact B) (hu : B ⊆ U) : weighted μ α B ≠ ⊤ :=
    weighted_finite hB.isClosed.measurableSet (integrable_local hB hu (h.finite B hB hu) hl.continuousOn) (ha B hB hu)
  have hf' (B : Set ℂ) (hB : IsCompact B) (hu : B ⊆ U) : weighted volume p B ≠ ⊤ :=
    weighted_finite hB.isClosed.measurableSet (hi B hB hu) ((he B hB hu).mono fun _ hx => hx.2.2)
  have hg (B : Set ℂ) (hB : IsCompact B) (hu : B ⊆ U) : IntegrableOn G B :=
    (integrable_factor hB hu (h.integrable B hB hu) hl.continuousOn).congr
      ((he B hB hu).mono fun _ hx => hx.1.symm)
  refine ⟨fun B hB hu => ?_,hG,hg,fun q hq hB hu => ?_⟩
  · rw [Measure.add_apply]
    exact ENNReal.add_ne_top.mpr ⟨hf B hB hu,hf' B hB hu⟩
  let B := tsupport q
  have hq' : LocallyLipschitzOn U q :=
    (hq.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).locallyLipschitz.locallyLipschitzOn
  have hmB : MeasurableSet B := hB.isClosed.measurableSet
  let s := fun x => q x * α x
  have hs : tsupport s ⊆ B := tsupport_mul_subset_left
  have hid := h.parts_local hU (local_mul hq' hl) hB.mul_right (hs.trans hu)
  change (∫ x, s x ∂μ) = -(∫ x, fderiv ℝ s x (H x)) at hid
  rw [← test_on hs,← pair_on hs] at hid
  have hpair : (∫ x in B, fderiv ℝ s x (H x)) =
      (∫ x in B, fderiv ℝ q x (G x)) + ∫ x in B, q x * p x := by
    have hi' : IntegrableOn (fun x => q x * p x) B := integrable_factor hB hu (hi B hB hu) hq'.continuousOn
    rw [← integral_add (integrable_pair hU hB hu hG (hg B hB hu) hq') hi']
    apply integral_congr_ae
    filter_upwards [he B hB hu,(bounds_on_compact hU hl hB hu).2] with x hx hα
    have hd := ((hq.differentiable (by simp) x).hasFDerivAt.mul hα.hasFDerivAt).fderiv
    change fderiv ℝ (q * α) x (H x) = _
    rw [hd,hx.1,map_smul]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,hx.2.1,add_comm]
  have hBq : tsupport q ⊆ B := Subset.rfl
  rw [← test_on hBq,← pair_on hBq,Measure.restrict_add,
    integral_add_measure (integrable_local hB hu (hf B hB hu) hq'.continuousOn)
      (integrable_local hB hu (hf' B hB hu) hq'.continuousOn),
    weighted_integral hmB hm (ha B hB hu),weighted_integral hmB hp ((he B hB hu).mono fun _ hx => hx.2.2)]
  rw [hpair] at hid
  unfold s at hid
  linarith

end
end ZilberPink.Energy.Weak
