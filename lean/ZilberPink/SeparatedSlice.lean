import ZilberPink.MinimalStabilizer
import ZilberPink.QuotientRegularDefs

/-!
# Slice coordinates relative to a quotient image

Local separation is only required on the preimage of the
specified subset. Even if the action on other flags is not
free, a regular slice germ descends to a regular quotient germ.
-/

namespace ZilberPink.Coordinates.PolarizedQuotient

open ComplexGerms Filter Set
open scoped Topology Matrix.Norms.Elementwise

variable {r k : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
  {Γ : Subgroup (RationalChange r)} {C : polarizedFrames w a Q}
  {A : Set (PolarizedQuotient w a Q Γ)} {U : Set (Mat r)}

/-- Total extension of the frame map on the lowering slice. -/
noncomputable def lowerFrame (C : polarizedFrames w a Q) (R : Mat r) : polarizedFrames w a Q := by
  classical
  exact if h : C.val * R ∈ polarizedFrames w a Q then ⟨C.val * R, h⟩ else C

theorem lowerFrame_one (C : polarizedFrames w a Q) : lowerFrame C 1 = C := by simp [lowerFrame]

theorem lowerFrame_spec {R : Mat r} (hR : R ∈ slicePreimage Γ C univ A) :
    (lowerFrame C R).val = C.val * R ∧ mk Γ (lowerFrame C R) ∈ A ∧
      R.det ≠ 0 ∧ (∀ i j, a j ≤ a i → R i j = (1 : Mat r) i j) := by
  obtain ⟨T, hT, rfl⟩ := hR
  have hr : lowerFrame C T.val = sliceFrame C univ T := by
    simp only [lowerFrame, dif_pos T.property.1.2.2, sliceFrame]
  exact ⟨congrArg Subtype.val hr, hr.symm ▸ (show mk Γ (sliceFrame C univ T) ∈ A from hT),
    T.property.1.1, T.property.1.2.1⟩

def relativeSlice (C : polarizedFrames w a Q) (A : Set (PolarizedQuotient w a Q Γ)) (U : Set (Mat r)) :
    Set (Mat r) := slicePreimage Γ C univ A ∩ (fun R => C.val * R) ⁻¹' U

noncomputable def relativeClass (C : polarizedFrames w a Q) (A : Set (PolarizedQuotient w a Q Γ))
    (U : Set (Mat r)) (T : relativeSlice C A U) : A :=
  ⟨mk Γ (lowerFrame C T.val), (lowerFrame_spec T.property.1).2.1⟩

theorem continuous_relativeClass : Continuous (relativeClass C A U) := by
  have hf : Continuous (fun T : relativeSlice C A U => lowerFrame C T.val) := by
    apply continuous_induced_rng.mpr
    have he : (fun T : relativeSlice C A U => (lowerFrame C T.val).val) =
        fun T => C.val * T.val := funext fun T => (lowerFrame_spec T.property.1).1
    change Continuous (fun T : relativeSlice C A U => (lowerFrame C T.val).val)
    rw [he]
    exact continuous_const.mul continuous_subtype_val
  exact (isQuotientMap_quotient_mk'.continuous.comp hf).subtype_mk _

theorem SeparatedOn.injective_relativeClass (h : SeparatedOn A U) : Function.Injective (relativeClass C A U) := by
  intro R T he
  obtain ⟨hr, hm, hd, hl⟩ := lowerFrame_spec R.property.1
  obtain ⟨ht, _, hd', hl'⟩ := lowerFrame_spec T.property.1
  have hs := h (lowerFrame C R.val) (lowerFrame C T.val)
    (hr.symm ▸ R.property.2) (ht.symm ▸ T.property.2) hm (congrArg Subtype.val he)
  rw [hr, ht] at hs
  exact Subtype.ext (LowerGauge.eq_of_lower_step_eq C.property.1 hd hd' hl hl' hs)

variable (hQ : ∀ e ∈ Γ, ∀ v u, pairing Q (e.l.mulVec v) (e.l.mulVec u) = pairing Q v u)

include hQ in
theorem eventually_relativeSlice (hU : U ∈ 𝓝 C.val) :
    ∀ᶠ B in 𝓝 C, mk Γ B ∈ A → let R := LowerGauge.sliceCoordinates a C.val B.val
      R ∈ relativeSlice C A U ∧ mk Γ (lowerFrame C R) = mk Γ B := by
  let q := LowerGauge.sliceCoordinates a C.val
  have ht : Tendsto (fun B => C.val * q B) (𝓝 C.val) (𝓝 C.val) := by
    have hc : ContinuousAt (fun B => C.val * q B) C.val :=
      continuousAt_const.mul (LowerGauge.analytic_sliceCoordinates a C.property.1).continuousAt
    simpa only [q, LowerGauge.sliceCoordinates_self a C.property.1, mul_one] using hc.tendsto
  have hv := continuous_subtype_val.tendsto C
  filter_upwards [hv.eventually (LowerGauge.eventually_sliceCoordinates a C.property.1),
    hv.eventually (ht.eventually hU)] with B hB hU hA
  have he (p : ℤ) : step a (C.val * q B.val) p = (1 : RationalChange r).l.mulVec '' step a B.val p :=
    (hB.2.2 p).trans (one_step_image _ _ _).symm
  have hm : q B.val ∈ slicePreimage Γ C univ A :=
    mem_slicePreimage_of_transport hQ hA Γ.one_mem hB.1 hB.2.1 he
  refine ⟨⟨hm, hU⟩, ((mk_eq_iff Γ B (lowerFrame C (q B.val))).mpr ⟨1, Γ.one_mem, ?_⟩).symm⟩
  rw [(lowerFrame_spec hm).1]
  exact he

include hQ in
theorem regularQuotient_of_locallySeparated (hh : LocallySeparated A C)
    (h : RegularAt (slicePreimage Γ C univ A) 1 k) : RegularQuotient A (mk Γ C) k := by
  classical
  obtain ⟨U, ho, hU, hi⟩ := hh.exists_open
  obtain ⟨ψ, q, hψ, hq, h₀, hl, hr⟩ := h
  let p := fun R => mk Γ (lowerFrame C R)
  let b := fun y => if he : ∃ R ∈ relativeSlice C A U, p R = y then he.choose else 1
  have hb (R : Mat r) (hR : R ∈ relativeSlice C A U) : b (p R) = R := by
    have he : ∃ T ∈ relativeSlice C A U, p T = p R := ⟨R, hR, rfl⟩
    simp only [b, dif_pos he]
    have hf : relativeClass C A U ⟨he.choose, he.choose_spec.1⟩ = relativeClass C A U ⟨R, hR⟩ :=
      Subtype.ext he.choose_spec.2
    exact congrArg Subtype.val (hi.injective_relativeClass hf)
  let g := p ∘ ψ
  let f := q ∘ b
  let n := LowerGauge.sliceCoordinates a C.val
  have hn := LowerGauge.analytic_sliceCoordinates a C.property.1
  have hc : n C.val = 1 := LowerGauge.sliceCoordinates_self a C.property.1
  have hm := eventually_relativeSlice (A := A) hQ (ho.mem_nhds hU)
  have he : ∀ᶠ B in 𝓝 C, mk Γ B ∈ A → b (mk Γ B) = n B.val := by
    filter_upwards [hm] with B hB hA
    obtain ⟨h₁, h₂⟩ := hB hA
    exact (congrArg b h₂.symm).trans (hb _ h₁)
  have hf : FrameHolomorphic A (mk Γ C) f :=
    ⟨C, rfl, q ∘ n, hq.comp_of_eq hn hc, he.mono fun _ hv ha => congrArg q (hv ha).symm⟩
  let F := fun t => C.val * ψ t
  have ha : AnalyticAt ℂ F 0 :=
    ((LinearMap.toContinuousLinearMap (LinearMap.mulLeft ℂ C.val)).analyticAt _).comp hψ
  have hc₀ : F 0 = C.val := by simp only [F, h₀, mul_one]
  have ht : Tendsto F (𝓝 0) (𝓝 C.val) := by simpa only [hc₀] using ha.continuousAt.tendsto
  have ht' : Tendsto (lowerFrame C ∘ ψ) (𝓝 0) (𝓝 C) :=
    tendsto_subtype_rng.mpr (ht.congr' (hl.mono fun _ h => (lowerFrame_spec h.1).1.symm))
  have hg₀ : g 0 = mk Γ C := by simp only [g, Function.comp_apply, h₀, p, lowerFrame_one]
  have hg : ContinuousAt g 0 := by
    change Tendsto g _ _
    rw [hg₀]
    exact ((isOpenQuotientMap Γ hQ).continuous.tendsto C).comp ht'
  have hh : ∀ᶠ t in 𝓝 0, g t ∈ A ∧ f (g t) = t := by
    filter_upwards [hl, ht.eventually (ho.mem_nhds hU)] with t ht hu
    exact ⟨(lowerFrame_spec ht.1).2.1, (congrArg q (hb _ ⟨ht.1, hu⟩)).trans ht.2⟩
  refine ⟨f, g, hf, hg, hg₀ ▸ hh.self_of_nhds.2, hg₀, hh, ?_, ?_⟩
  · have ht : Tendsto n (𝓝 C.val) (𝓝 1) := by rw [← hc]; exact hn.continuousAt.tendsto
    have hx := (hm.and he).and ((ht.comp (continuous_subtype_val.tendsto C)).eventually hr)
    filter_upwards [(isOpenQuotientMap Γ hQ).isOpenMap.image_mem_nhds hx] with y hy hyA
    obtain ⟨B, ⟨⟨hm, he⟩, hr⟩, rfl⟩ := hy
    obtain ⟨hv, heq⟩ := hm hyA
    change p (ψ (q (b (mk Γ B)))) = mk Γ B
    rw [he hyA, show ψ (q (n B.val)) = n B.val from hr hv.1]
    exact heq
  · intro v hv
    obtain ⟨L, hL, hv⟩ := (frameHolomorphic_iff hQ C).mp hv
    apply (hL.comp_of_eq ha hc₀).congr
    filter_upwards [hl, ht'.eventually hv] with t ht hv
    obtain ⟨he, hm, _⟩ := lowerFrame_spec ht.1
    exact (congrArg L he.symm).trans (hv hm)

end ZilberPink.Coordinates.PolarizedQuotient
