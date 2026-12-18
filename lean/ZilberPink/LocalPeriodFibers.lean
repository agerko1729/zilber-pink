import ZilberPink.FinitePeriodPreimage
import ZilberPink.GermAnalytic
import ZilberPink.QuotientExtension

/-!
# Fibers of the period map near a marked point

After shrinking around one source point, equality with its
period class is equivalent to equality with its marked flag.
The stabilizer can be nontrivial. Holomorphic functions on
the polarized quotient pull back to analytic source germs.
-/

namespace ZilberPink.Coordinates

open Set Filter PolarizedQuotient
open scoped Topology Matrix.Norms.Elementwise

variable {r : ℕ} {Γ : Subgroup (RationalChange r)}

theorem PolarizedQuotient.FrameHolomorphic.near {w : ℤ} {a : Fin r → ℤ}
    {Q : Matrix (Fin r) (Fin r) ℚ} {A : Set (PolarizedQuotient w a Q Γ)}
    {p : PolarizedQuotient w a Q Γ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : PolarizedQuotient w a Q Γ → E} (hf : FrameHolomorphic A p f)
    (hQ : ∀ e ∈ Γ, ∀ v u, pairing Q (e.l.mulVec v) (e.l.mulVec u) = pairing Q v u) :
    ∀ᶠ y in 𝓝 p, FrameHolomorphic A y f := by
  obtain ⟨C, rfl, F, hF, he⟩ := hf
  have ha := (continuous_subtype_val.tendsto C).eventually hF.eventually_analyticAt
  have ht := (isOpenQuotientMap (w := w) (a := a) Γ hQ).isOpenMap.image_mem_nhds
    (ha.and he.eventually_nhds)
  filter_upwards [ht] with y hy
  obtain ⟨B, hb, rfl⟩ := hy
  exact ⟨B, rfl, F, hb.1, hb.2⟩

namespace Variation

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n d k : ℕ} {M : ProjectiveModel X n}
  (V : Variation M r) {x i z : X} (hΓ : V.monodromyGroup z ≤ Γ)
  (hQ : ∀ e ∈ Γ, ∀ v u, pairing (V.Q z) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q z) v u)

include hQ in
theorem germAnalytic_of_frameHolomorphic (hs : M.Smooth)
    {f : PolarizedQuotient V.weight V.label (V.Q z) Γ → Vec k}
    (hf : FrameHolomorphic univ (V.polarizedPeriodMap hΓ (M.point x)) f) :
    M.GermAnalytic (f ∘ V.polarizedPeriodMap hΓ ∘ M.point) x := by
  obtain ⟨L⟩ := hs.2.exists_local_plot x
  apply ProjectiveModel.GermAnalytic.of_plot L
  obtain ⟨B, hB, hb⟩ := V.polarizedPeriodMap_plot_lift hΓ L.plot
  obtain ⟨C, hc, he⟩ := hb.self_of_nhds
  rw [L.center] at he
  rw [← he] at hf
  obtain ⟨F, hF, hv⟩ := (frameHolomorphic_iff hQ C).mp hf
  apply (hF.comp_of_eq hB hc.symm).congr
  rw [nhds_subtype, hc] at hv
  obtain ⟨U, hu, hh⟩ := mem_comap.mp hv
  filter_upwards [hb, hB.continuousAt.tendsto.eventually hu] with t ht htu
  obtain ⟨D, hd, he'⟩ := ht
  have h := hh (a := D) (show D.val ∈ U from hd.symm ▸ htu) (mem_univ _)
  change F (B t) = f (V.polarizedPeriodMap hΓ (M.point (L.g t)))
  rwa [hd, he'] at h

include hQ in
theorem near_polarizedPeriod_eq_iff (hI : ∀ e ∈ Γ, e.integral) (hs : M.Smooth) (hi : x ∈ V.patch i) :
    M.Near x (fun y => V.polarizedPeriodMap hΓ (M.point y) = V.polarizedPeriodMap hΓ (M.point x) ↔
      y ∈ V.flagFiber i x) := by
  letI := M.pathConnected_points
  obtain ⟨L⟩ := hs.2.exists_local_plot x
  have hi' := L.center.symm ▸ hi
  have hn := L.plot.eventually_of_near (V.openPatch i _ hi')
  obtain ⟨B, hB⟩ := V.transversality i _ L.g L.plot hn
  obtain ⟨e, he⟩ := V.plot_in_marked_fiber L.plot hi' hB
    (PathConnectedSpace.somePath (M.point (L.g 0)) (M.point z))
  let F := fun t => e.l * B t
  have ha : AnalyticAt ℂ F 0 := by
    change AnalyticAt ℂ (fun t j k => F t j k) 0
    exact analyticAt_pi_iff.mpr fun j => analyticAt_pi_iff.mpr
      (analytic_mul_frame (A := fun _ => e.l) (fun _ _ => analyticAt_const) hB.analytic j)
  have hl : ∀ᶠ t in 𝓝 0, ∃ C : polarizedFrames V.weight V.label (V.Q z), C.val = F t ∧
      PolarizedQuotient.mk Γ C = V.polarizedPeriodMap hΓ (M.point (L.g t)) ∧
      ∀ p, step V.label C.val p = e.l.mulVec '' step V.label (V.H i (L.g t)) p := by
    filter_upwards [he, hB.flags] with t ht hb
    obtain ⟨hd, γ, hγ⟩ := ht
    have hp : F t ∈ polarizedFrames V.weight V.label (V.Q z) :=
      ⟨hd, (V.transportedFrame γ).val, V.polarized_transportedFrame γ,
        fun p => (hγ p).trans (V.step_transportedFrame γ p).symm⟩
    refine ⟨⟨F t, hp⟩, rfl, forget_injective Γ ?_, fun p => ?_⟩
    · rw [V.forget_polarizedPeriodMap, M.value_point]
      have h := (V.periodMap_eq_periodClass_iff z (L.g t) ⟨F t, hd⟩).mpr ⟨γ, hγ⟩
      exact (congrArg (V.toFlagQuotient hΓ) h).symm
    · exact (columnSpace_mul _ _ _).trans (congrArg (e.l.mulVec '' ·) (hb.2 p))
  obtain ⟨C, hc, hm, hf⟩ := hl.self_of_nhds
  rw [L.center] at hm hf
  have h := eventually_mk_eq_center hQ hI C
  rw [nhds_subtype, hc] at h
  obtain ⟨U, hu, hh⟩ := mem_comap.mp h
  apply L.near_of_eventually
  filter_upwards [hn, hl, ha.continuousAt.tendsto.eventually hu] with t ht hl htu
  obtain ⟨D, hd, hm', hf'⟩ := hl
  have h' : PolarizedQuotient.mk Γ D = PolarizedQuotient.mk Γ C ↔ flagMatch V.label D.val (F 0) = 0 :=
    hh (a := D) (show D.val ∈ U from hd.symm ▸ htu)
  rw [← hc, flagMatch_eq_zero _ D.property.1 C.property.1, hm, hm'] at h'
  have heq : Function.Injective (e.l.mulVec '' ·) := Set.image_injective.mpr
    (Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr e.det_left_ne_zero)))
  rw [h']
  constructor
  · exact fun h => ⟨ht, fun p => heq ((hf p).symm.trans ((h p).symm.trans (hf' p)))⟩
  · exact fun h p => (hf' p).trans ((congrArg (e.l.mulVec '' ·) (h.2 p).symm).trans (hf p).symm)

end Variation
end ZilberPink.Coordinates
