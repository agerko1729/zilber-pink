import ZilberPink.QuotientRegularDefs
import ZilberPink.FlagStabilizer

/-!
# Extending holomorphic functions from quotient subset germs

Normalize the nearby flags, then average a holomorphic
ambient-frame extension over the finite central stabilizer.
The result agrees with the original function on the specified
subset germ. Nearby equivalent frames have the same average,
so it descends to a germ on the whole quotient.
-/

namespace ZilberPink.Coordinates.PolarizedQuotient

open Filter Set
open scoped Topology Matrix.Norms.Elementwise

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
  {Γ : Subgroup (RationalChange r)}
  (hQ : ∀ e ∈ Γ, ∀ v u, pairing Q (e.l.mulVec v) (e.l.mulVec u) = pairing Q v u)
  (hI : ∀ e ∈ Γ, e.integral) (C : polarizedFrames w a Q)

private def Normalized (e : flagStabilizer Γ C) (B : polarizedFrames w a Q) (R : Mat r) : Prop :=
  R ∈ flagSlice a (polarizedFrames w a Q) C.val ∧
    ∀ p, step a (C.val * R) p = e.val.l.mulVec '' step a B.val p

include hQ in
private theorem normalized_transport (e : flagStabilizer Γ C) :
    ∃ f : Mat r → Mat r, AnalyticAt ℂ f C.val ∧ f C.val = 1 ∧
      ∀ᶠ B in 𝓝 C, Normalized C e B (f B.val) := by
  obtain ⟨g, hg, hg₀, h⟩ := exists_stabilizer_germ hQ e univ
  let s := LowerGauge.sliceCoordinates a C.val
  have hs := LowerGauge.analytic_sliceCoordinates a C.property.1
  have hs₀ : s C.val = 1 := LowerGauge.sliceCoordinates_self a C.property.1
  have ht : Tendsto s (𝓝 C.val) (𝓝 1) := by
    rw [← hs₀]
    exact hs.continuousAt
  refine ⟨g ∘ s, hg.comp_of_eq hs hs₀, (congrArg g hs₀).trans hg₀, ?_⟩
  filter_upwards [(continuous_subtype_val.tendsto C).eventually
    (LowerGauge.eventually_sliceCoordinates a C.property.1),
    (ht.comp (continuous_subtype_val.tendsto C)).eventually h] with B hB h
  have hm : s B.val ∈ slicePreimage Γ C univ univ :=
    mem_slicePreimage_of_transport hQ (B := B) (mem_univ _) Γ.one_mem hB.1 hB.2.1
      (fun p => (hB.2.2 p).trans (one_step_image _ _ _).symm)
  obtain ⟨⟨R, _, hR⟩, he⟩ := h hm
  change R.val = (g ∘ s) B.val at hR
  refine ⟨hR ▸ R.property.1, fun p => ?_⟩
  exact (he p).trans (congrArg (e.val.l.mulVec '' ·) (hB.2.2 p))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {A : Set (PolarizedQuotient w a Q Γ)} {x : PolarizedQuotient w a Q Γ}
  {v : PolarizedQuotient w a Q Γ → E}

include hQ hI in
private theorem invariant_extension (hv : FrameHolomorphic A (mk Γ C) v) :
    ∃ H : Mat r → E, AnalyticAt ℂ H C.val ∧
      (∀ᶠ B in 𝓝 C, mk Γ B ∈ A → H B.val = v (mk Γ B)) ∧
      ∀ᶠ p in 𝓝 (C, C), mk Γ p.1 = mk Γ p.2 → H p.1.val = H p.2.val := by
  classical
  obtain ⟨F, hF, he⟩ := (frameHolomorphic_iff hQ C).mp hv
  let K := flagStabilizer Γ C
  haveI : Finite K := finite_flagStabilizer hQ hI C
  letI := Fintype.ofFinite K
  choose f ha h₀ hf using fun e : K => normalized_transport hQ C e
  let L := LinearMap.toContinuousLinearMap (LinearMap.mulLeft ℂ C.val)
  let g := fun (e : K) R => L (f e R)
  have hg (e : K) : AnalyticAt ℂ (g e) C.val := (L.analyticAt _).comp (ha e)
  have hg₀ (e : K) : g e C.val = C.val := by
    change C.val * f e C.val = C.val
    rw [h₀, mul_one]
  let H := fun R => (Fintype.card K : ℂ)⁻¹ • ∑ e : K, F (g e R)
  have hH : AnalyticAt ℂ H C.val :=
    analyticAt_const.smul (Finset.analyticAt_fun_sum _ fun e _ => hF.comp_of_eq (hg e) (hg₀ e))
  have hn := eventually_all.mpr hf
  refine ⟨H, hH, ?_, ?_⟩
  · rw [nhds_subtype] at he
    obtain ⟨U, hU, hu⟩ := mem_comap.mp he
    have hclose (e : K) : ∀ᶠ B in 𝓝 C, g e B.val ∈ U := by
      have ht : Tendsto (g e) (𝓝 C.val) (𝓝 C.val) := by simpa only [hg₀] using (hg e).continuousAt.tendsto
      exact (ht.comp (continuous_subtype_val.tendsto C)).eventually hU
    filter_upwards [hn, eventually_all.mpr hclose] with B hB hm hA
    have hval (e : K) : F (g e B.val) = v (mk Γ B) := by
      let T : polarizedFrames w a Q := ⟨g e B.val, (hB e).1.2.2⟩
      have he : mk Γ B = mk Γ T := (mk_eq_iff Γ _ _).mpr ⟨e.val, e.property.1, (hB e).2⟩
      exact (hu (a := T) (hm e) (he ▸ hA)).trans (congrArg v he.symm)
    simp only [H, hval, Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  · filter_upwards [eventually_mk_eq_iff_stabilizer hQ hI C,
      (continuous_fst.tendsto (C, C)).eventually hn, (continuous_snd.tendsto (C, C)).eventually hn]
      with p hp h₁ h₂ he
    obtain ⟨b, hb⟩ := hp.mp he
    have heq (e : K) : f e p.2.val = f (e * b) p.1.val := by
      have hj := h₂ e
      have hk := h₁ (e * b)
      refine LowerGauge.eq_of_lower_step_eq C.property.1 hj.1.1 hk.1.1 hj.1.2.1 hk.1.2.1 fun l => ?_
      rw [hj.2, hk.2, hb, show (e * b).val = e.val.comp b.val from rfl, RationalChange.comp_image]
    have hsum : (∑ e : K, F (g e p.2.val)) = ∑ e : K, F (g e p.1.val) :=
      Fintype.sum_equiv (Equiv.mulRight b) _ _ fun e => congrArg (F ∘ L) (heq e)
    simp only [H, hsum]

include hQ hI in
/-- On an arbitrary quotient subset germ, a function passing
the relative test extends holomorphically to the quotient germ.
The group may have nontrivial stabilizers. -/
theorem FrameHolomorphic.exists_extension (hv : FrameHolomorphic A x v) :
    ∃ g : PolarizedQuotient w a Q Γ → E, FrameHolomorphic univ x g ∧
      ∀ᶠ y in 𝓝 x, y ∈ A → g y = v y := by
  classical
  obtain ⟨C, rfl⟩ := Quotient.exists_rep x
  obtain ⟨H, hH, he, hi⟩ := invariant_extension hQ hI C hv
  obtain ⟨U, hU, W, hW, hUW⟩ := mem_nhds_prod_iff.mp hi
  let D := U ∩ W
  have hD : D ∈ 𝓝 C := inter_mem hU hW
  let g := fun y => if h : y ∈ mk Γ '' D then H h.choose.val else 0
  have hg (B) (hB : B ∈ D) : g (mk Γ B) = H B.val := by
    have hm : mk Γ B ∈ mk Γ '' D := ⟨B, hB, rfl⟩
    simp only [g, dif_pos hm]
    exact hUW (a := (hm.choose, B)) ⟨hm.choose_spec.1.1, hB.2⟩ hm.choose_spec.2
  refine ⟨g, ⟨C, rfl, H, hH, ?_⟩, ?_⟩
  · filter_upwards [hD] with B hb _
    exact (hg B hb).symm
  · have hn := (isOpenQuotientMap (w := w) (a := a) Γ hQ).isOpenMap.image_mem_nhds (inter_mem hD he)
    filter_upwards [hn] with y hy hA
    obtain ⟨B, ⟨hB, he⟩, rfl⟩ := hy
    exact (hg B hB).trans (he hA)

include hQ hI in
theorem frameHolomorphic_iff_extension :
    FrameHolomorphic A x v ↔ ∃ g : PolarizedQuotient w a Q Γ → E,
      FrameHolomorphic univ x g ∧ ∀ᶠ y in 𝓝 x, y ∈ A → g y = v y := by
  refine ⟨FrameHolomorphic.exists_extension hQ hI, ?_⟩
  rintro ⟨g, ⟨C, rfl, F, hf, he⟩, hg⟩
  refine ⟨C, rfl, F, hf, ?_⟩
  filter_upwards [he, ((isOpenQuotientMap Γ hQ).continuous.tendsto C).eventually hg] with B he hg hA
  exact (he (mem_univ _)).trans (hg hA)

end ZilberPink.Coordinates.PolarizedQuotient
