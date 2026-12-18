import ZilberPink.FlagStabilizer
import ZilberPink.QuotientRegularDefs

/-!
# A curve parameter above the polarized quotient

A regular lifted curve admits a local parameter before taking
the stabilizer quotient. Relative holomorphic functions on the
quotient are exactly those analytic in this parameter.
-/

namespace ZilberPink.Coordinates.PolarizedQuotient

open Filter Set ComplexGerms
open scoped Topology Matrix.Norms.Elementwise

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
  {Γ : Subgroup (RationalChange r)} {C : polarizedFrames w a Q}
  {A : Set (PolarizedQuotient w a Q Γ)}

structure SliceCurve (C : polarizedFrames w a Q) (A : Set (PolarizedQuotient w a Q Γ)) where
  ψ : ℂ → Mat r
  q : Mat r → ℂ
  analytic : AnalyticAt ℂ ψ 0
  analytic_q : AnalyticAt ℂ q 1
  center : ψ 0 = 1
  lands : ∀ᶠ t in 𝓝 0, ψ t ∈ slicePreimage Γ C univ A ∧ q (ψ t) = t
  recovers : ∀ᶠ R in 𝓝 1, R ∈ slicePreimage Γ C univ A → ψ (q R) = R

theorem nonempty_sliceCurve (hs : RegularAt (slicePreimage Γ C univ A) 1 1) :
    Nonempty (SliceCurve C A) := by
  obtain ⟨ψ, q, hψ, hq, hc, hl, hr⟩ := hs
  let L : ℂ → Vec 1 := fun t _ => t
  have ha : AnalyticAt ℂ L 0 := analyticAt_pi_iff.mpr fun _ => analyticAt_id
  have he (v : Vec 1) : L (v 0) = v := funext fun i => congrArg v (Subsingleton.elim _ i)
  refine ⟨⟨ψ ∘ L, fun R => q R 0, hψ.comp_of_eq ha rfl, analyticAt_pi_iff.mp hq 0, hc, ?_, ?_⟩⟩
  · filter_upwards [ha.continuousAt.tendsto.eventually hl] with t ht
    exact ⟨ht.1, congrFun ht.2 0⟩
  · filter_upwards [hr] with R hR hm
    exact (congrArg ψ (he (q R))).trans (hR hm)

namespace SliceCurve

variable (D : SliceCurve C A)

theorem q_one : D.q 1 = 0 := by simpa only [D.center] using D.lands.self_of_nhds.2

theorem tendsto_ψ : Tendsto D.ψ (𝓝 0) (𝓝 1) := by
  simpa only [D.center] using D.analytic.continuousAt.tendsto

noncomputable def frame (t : ℂ) : Mat r := C.val * D.ψ t

theorem frame_zero : D.frame 0 = C.val := by rw [frame, D.center, mul_one]

theorem analytic_frame : AnalyticAt ℂ D.frame 0 :=
  ((LinearMap.toContinuousLinearMap (LinearMap.mulLeft ℂ C.val)).analyticAt _).comp D.analytic

/-- The value away from the polarized locus is irrelevant to the germ. -/
noncomputable def lift (t : ℂ) : polarizedFrames w a Q := by
  classical
  exact if h : D.frame t ∈ polarizedFrames w a Q then ⟨D.frame t, h⟩ else C

noncomputable def φ : ℂ → PolarizedQuotient w a Q Γ := PolarizedQuotient.mk Γ ∘ D.lift

theorem lift_val {t : ℂ} (h : D.ψ t ∈ slicePreimage Γ C univ A) :
    (D.lift t).val = D.frame t ∧ D.φ t ∈ A := by
  obtain ⟨R, hR, he⟩ := h
  have hm : D.frame t ∈ polarizedFrames w a Q := by
    rw [frame, ← he]
    exact R.property.1.2.2
  have hh : (D.lift t).val = D.frame t := by simp [lift, hm]
  have heq : D.lift t = sliceFrame C univ R := Subtype.ext (hh.trans (congrArg (C.val * ·) he.symm))
  refine ⟨hh, ?_⟩
  change PolarizedQuotient.mk Γ (D.lift t) ∈ A
  rw [heq]
  exact hR

theorem lift_zero : D.lift 0 = C :=
  Subtype.ext ((D.lift_val D.lands.self_of_nhds.1).1.trans D.frame_zero)

theorem φ_zero : D.φ 0 = PolarizedQuotient.mk Γ C := congrArg (PolarizedQuotient.mk Γ) D.lift_zero

theorem tendsto_lift : Tendsto D.lift (𝓝 0) (𝓝 C) := by
  rw [nhds_subtype, tendsto_comap_iff]
  have ht : Tendsto D.frame (𝓝 0) (𝓝 C.val) := by
    simpa only [D.frame_zero] using D.analytic_frame.continuousAt.tendsto
  exact ht.congr' (D.lands.mono fun _ h => (D.lift_val h.1).1.symm)

theorem eventually_φ_mem : ∀ᶠ t in 𝓝 0, D.φ t ∈ A :=
  D.lands.mono fun _ h => (D.lift_val h.1).2

theorem eq_of_steps {s t : ℂ}
    (hs : D.ψ s ∈ slicePreimage Γ C univ A ∧ D.q (D.ψ s) = s)
    (ht : D.ψ t ∈ slicePreimage Γ C univ A ∧ D.q (D.ψ t) = t)
    (he : ∀ p, step a (D.frame s) p = step a (D.frame t) p) : s = t := by
  obtain ⟨R, _, hR⟩ := hs.1
  obtain ⟨T, _, hT⟩ := ht.1
  have hr : D.ψ s ∈ sliceDomain C univ := hR ▸ R.property
  have ht' : D.ψ t ∈ sliceDomain C univ := hT ▸ T.property
  have hh := LowerGauge.eq_of_lower_step_eq C.property.1 hr.1.1 ht'.1.1 hr.1.2.1 ht'.1.2.1 he
  exact hs.2.symm.trans ((congrArg D.q hh).trans ht.2)

noncomputable def param : Mat r → ℂ := D.q ∘ LowerGauge.sliceCoordinates a C.val

theorem param_center : D.param C.val = 0 := by
  rw [param, Function.comp_apply, LowerGauge.sliceCoordinates_self a C.property.1, D.q_one]

theorem analytic_param : AnalyticAt ℂ D.param C.val :=
  D.analytic_q.comp_of_eq (LowerGauge.analytic_sliceCoordinates a C.property.1)
    (LowerGauge.sliceCoordinates_self a C.property.1)

variable (hQ : ∀ e ∈ Γ, ∀ v u, pairing Q (e.l.mulVec v) (e.l.mulVec u) = pairing Q v u)

include hQ in
theorem continuousAt_φ : ContinuousAt D.φ 0 := by
  change Tendsto D.φ (𝓝 0) (𝓝 (D.φ 0))
  rw [D.φ_zero]
  exact ((isOpenQuotientMap Γ hQ).continuous.tendsto C).comp D.tendsto_lift

include hQ in
theorem eventually_recovers_class :
    ∀ᶠ B in 𝓝 C, PolarizedQuotient.mk Γ B ∈ A → D.φ (D.param B.val) = PolarizedQuotient.mk Γ B := by
  let g := LowerGauge.sliceCoordinates a C.val
  have ht : Tendsto g (𝓝 C.val) (𝓝 1) := by
    simpa only [LowerGauge.sliceCoordinates_self a C.property.1] using
      (LowerGauge.analytic_sliceCoordinates a C.property.1).continuousAt.tendsto
  have hc := continuous_subtype_val.tendsto C
  filter_upwards [hc.eventually (LowerGauge.eventually_sliceCoordinates a C.property.1),
    hc.eventually (ht.eventually D.recovers)] with B hB hr hm
  have he (p : ℤ) : step a (C.val * g B.val) p = (1 : RationalChange r).l.mulVec '' step a B.val p :=
    (hB.2.2 p).trans (one_step_image _ _ _).symm
  have hmem : g B.val ∈ slicePreimage Γ C univ A :=
    mem_slicePreimage_of_transport hQ hm Γ.one_mem hB.1 hB.2.1 he
  have hh : D.ψ (D.param B.val) = g B.val := hr hmem
  have hl := (D.lift_val (hh.symm ▸ hmem)).1
  apply Eq.symm
  refine (mk_eq_iff Γ B (D.lift (D.param B.val))).mpr ⟨1, Γ.one_mem, fun p => ?_⟩
  rw [hl, frame, hh, he]

include hQ in
theorem covers (U : Set ℂ) (hU : U ∈ 𝓝 (0 : ℂ)) :
    ∀ᶠ y in 𝓝 (PolarizedQuotient.mk Γ C), y ∈ A → ∃ u ∈ U, D.φ u = y := by
  have ht : Tendsto D.param (𝓝 C.val) (𝓝 0) := by
    simpa only [D.param_center] using D.analytic_param.continuousAt.tendsto
  have hh := (D.eventually_recovers_class hQ).and ((ht.comp (continuous_subtype_val.tendsto C)).eventually hU)
  filter_upwards [(isOpenQuotientMap Γ hQ).isOpenMap.image_mem_nhds hh] with y hy hm
  obtain ⟨B, hB, rfl⟩ := hy
  exact ⟨D.param B.val, hB.2, hB.1 hm⟩

include hQ in
theorem frameHolomorphic_iff_analytic (v : PolarizedQuotient w a Q Γ → ℂ) :
    FrameHolomorphic A (PolarizedQuotient.mk Γ C) v ↔ AnalyticAt ℂ (v ∘ D.φ) 0 := by
  rw [frameHolomorphic_iff hQ C]
  constructor
  · rintro ⟨f, hf, he⟩
    apply (hf.comp_of_eq D.analytic_frame D.frame_zero).congr
    filter_upwards [D.lands, D.tendsto_lift.eventually he] with t ht he
    obtain ⟨hl, hm⟩ := D.lift_val ht.1
    exact (congrArg f hl.symm).trans (he hm)
  · intro hv
    refine ⟨(v ∘ D.φ) ∘ D.param, hv.comp_of_eq D.analytic_param D.param_center, ?_⟩
    exact (D.eventually_recovers_class hQ).mono fun _ h hm => congrArg v (h hm)

end SliceCurve
end ZilberPink.Coordinates.PolarizedQuotient
