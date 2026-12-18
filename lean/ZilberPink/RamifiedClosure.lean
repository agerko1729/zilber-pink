import ZilberPink.FlagStabilizer
import ZilberPink.QuotientRegularDefs
import ZilberPink.SliceClosure

/-!
# Closure of a regular lifted germ

Local normalization and the open frame projection identify
the quotient locus with its closure near a regular lifted
germ. This uses no injectivity of the slice projection. An
isolated point upstairs gives an isolated point downstairs.
-/

namespace ZilberPink.Coordinates.PolarizedQuotient

open ComplexGerms Filter Set
open scoped Topology Matrix.Norms.Elementwise

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {Γ : Subgroup (RationalChange r)} {C : polarizedFrames w a Q}
    {A : Set (PolarizedQuotient w a Q Γ)} {k : ℕ}
    (hQ : ∀ e ∈ Γ, ∀ v u, pairing Q (e.l.mulVec v) (e.l.mulVec u) = pairing Q v u)

include hQ in
private theorem eventually_mem_normalized_iff :
    ∀ᶠ B in 𝓝 C, LowerGauge.sliceCoordinates a C.val B.val ∈ slicePreimage Γ C univ A ↔ mk Γ B ∈ A := by
  filter_upwards [(continuous_subtype_val.tendsto C).eventually
    (LowerGauge.eventually_sliceCoordinates a C.property.1)] with B hB
  have he (p : ℤ) : step a (C.val * LowerGauge.sliceCoordinates a C.val B.val) p =
      (1 : RationalChange r).l.mulVec '' step a B.val p := (hB.2.2 p).trans (one_step_image _ _ _).symm
  constructor
  · rintro ⟨R, hR, hr⟩
    have h : mk Γ B = sliceClass Γ C univ R :=
      (mk_eq_iff Γ _ _).mpr ⟨1, Γ.one_mem, fun p => by
        change step a (C.val * R.val) p = _
        rw [hr, he]⟩
    exact h.symm ▸ hR
  · exact fun hm => mem_slicePreimage_of_transport hQ hm Γ.one_mem hB.1 hB.2.1 he

include hQ in
/-- The quotient locus contains its closure near the central class
whenever the full lifted slice is a regular germ. -/
theorem eventually_mem_of_regular_slice (hs : RegularAt (slicePreimage Γ C univ A) 1 k) :
    ∀ᶠ y in 𝓝 (mk Γ C), y ∈ closure A → y ∈ A := by
  let g := LowerGauge.sliceCoordinates a C.val
  have ha := LowerGauge.analytic_sliceCoordinates a C.property.1
  have ht : Tendsto g (𝓝 C.val) (𝓝 1) := by
    simpa only [LowerGauge.sliceCoordinates_self a C.property.1] using ha.continuousAt.tendsto
  have hc := continuous_subtype_val.tendsto C
  have he := eventually_mem_normalized_iff (C := C) (A := A) hQ
  have ho := (isOpenQuotientMap (w := w) (a := a) Γ hQ).isOpenMap
  have hh : ∀ᶠ B in 𝓝 C, mk Γ B ∈ closure A → mk Γ B ∈ A := by
    filter_upwards [he.eventually_nhds, hc.eventually ha.eventually_analyticAt,
      (ht.comp hc).eventually hs.eventually_mem_of_mem_closure] with B hb hB hr hm
    apply hb.self_of_nhds.mp
    apply hr
    have hfreq := mem_closure_iff_frequently.mp (ho.preimage_closure_subset_closure_preimage hm)
    have ht' := hB.continuousAt.tendsto.comp (continuous_subtype_val.tendsto B)
    exact mem_closure_iff_frequently.mpr (ht'.frequently ((hfreq.and_eventually hb).mono fun _ h => h.2.mpr h.1))
  filter_upwards [ho.image_mem_nhds hh] with y hy
  obtain ⟨B, hB, rfl⟩ := hy
  exact hB

include hQ in
theorem regularAt_slicePreimage_closure (hs : RegularAt (slicePreimage Γ C univ A) 1 k) :
    RegularAt (slicePreimage Γ C univ (closure A)) 1 k := by
  have h := ((isOpenQuotientMap Γ hQ).continuous.tendsto C).eventually
    (eventually_mem_of_regular_slice hQ hs)
  rw [nhds_subtype] at h
  obtain ⟨U, hU, hu⟩ := mem_comap.mp h
  have ht : Tendsto (fun R : Mat r => C.val * R) (𝓝 1) (𝓝 C.val) := by
    simpa using (continuous_const.mul continuous_id :
      Continuous (fun R : Mat r => C.val * R)).tendsto 1
  obtain ⟨ψ, q, hψ, hq, hc, hl, hr⟩ := hs
  refine ⟨ψ, q, hψ, hq, hc, hl.mono fun _ hv =>
    ⟨image_mono (preimage_mono subset_closure) hv.1, hv.2⟩, ?_⟩
  filter_upwards [ht.eventually hU, hr] with R hR he hm
  obtain ⟨T, hT, rfl⟩ := hm
  exact he ⟨T, hu (a := sliceFrame C univ T) hR hT, rfl⟩

include hQ in
theorem regularQuotient_zero_of_slice (hs : RegularAt (slicePreimage Γ C univ A) 1 0) :
    RegularQuotient A (mk Γ C) 0 := by
  obtain ⟨ψ, q, _, _, hc, hl, hr⟩ := hs
  have he := eventually_mem_normalized_iff (C := C) (A := A) hQ
  have hm : mk Γ C ∈ A := by
    apply he.self_of_nhds.mp
    rw [LowerGauge.sliceCoordinates_self a C.property.1, ← hc]
    exact hl.self_of_nhds.1
  have ht : Tendsto (LowerGauge.sliceCoordinates a C.val) (𝓝 C.val) (𝓝 1) := by
    simpa only [LowerGauge.sliceCoordinates_self a C.property.1] using
      (LowerGauge.analytic_sliceCoordinates a C.property.1).continuousAt.tendsto
  have hb := continuous_subtype_val.tendsto C
  have hi : ∀ᶠ B in 𝓝 C, mk Γ B ∈ A → mk Γ C = mk Γ B := by
    filter_upwards [he, (ht.comp hb).eventually hr,
      hb.eventually (LowerGauge.eventually_sliceCoordinates a C.property.1)] with B hB hr hs h
    have hh : LowerGauge.sliceCoordinates a C.val B.val = 1 :=
      (hr (hB.mpr h)).symm.trans ((congrArg ψ (Subsingleton.elim _ 0)).trans hc)
    refine (mk_eq_iff Γ C B).mpr ⟨1, Γ.one_mem, fun p => ?_⟩
    rw [one_step_image, ← hs.2.2 p, hh, mul_one]
  refine ⟨fun _ => 0, fun _ => mk Γ C, ⟨C, rfl, fun _ => 0, analyticAt_const, .of_forall fun _ _ => rfl⟩,
    continuousAt_const, rfl, rfl, .of_forall fun _ => ⟨hm, Subsingleton.elim _ _⟩, ?_, fun _ _ => analyticAt_const⟩
  filter_upwards [(isOpenQuotientMap Γ hQ).isOpenMap.image_mem_nhds hi] with y hy
  obtain ⟨B, hB, rfl⟩ := hy
  exact hB

end ZilberPink.Coordinates.PolarizedQuotient
