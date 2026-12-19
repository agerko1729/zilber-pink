import ZilberPink.NPFiber
import ZilberPink.NPOpen
import ZilberPink.ProjectiveConnected

/-!
# A dense family of finite fibers

Noether normalization of an affine chart of the subvariety
has a principal open where all points lie in the chart and
lift holomorphically. The chart need only be locally closed.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open PrimeChart Set Filter
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n : ℕ} (M : ProjectiveModel X n)

theorem exists_normalizationOpen (Y : Subvariety X) : ∃ d, Nonempty (M.NormalizationOpen Y d) := by
  classical
  obtain ⟨x, hx⟩ := Y.isIrreducible.nonempty
  obtain ⟨j, hxj⟩ : ∃ j, M.rep x j ≠ 0 := by
    by_contra! he
    exact M.nonzero x (funext he)
  have hj : ∃ x ∈ (Y : Set X), M.rep x j ≠ 0 := ⟨x, hx, hxj⟩
  let P := M.chartPrime j Y hj
  obtain ⟨p, hp, hc⟩ := M.exists_affinePiece_equation j Y hj
  obtain ⟨d, _, f, hi, hint⟩ := exists_integral_inj_algHom_of_quotient P.asIdeal P.isPrime.ne_top
  algebraize [f.toRingHom]
  letI : FaithfulSMul (Pol d) (Coord P) := (faithfulSMul_iff_algebraMap_injective _ _).mpr hi
  letI : Algebra.IsIntegral (Pol d) (Coord P) := ⟨hint⟩
  obtain ⟨Q, hQ, hgood⟩ := exists_projection_test (d := d) P hp
  let S := fun t : Vec d => {y | y ∈ (Y : Set X) ∧ M.rep y j ≠ 0 ∧ M.chart j y ∈ projectionFiber P t}
  have hrec (t : Vec d) (ht : MvPolynomial.eval t Q ≠ 0) (w : Vec n) (hw : w ∈ projectionFiber P t) :
      ∃ y ∈ S t, M.chart j y = w := by
    obtain ⟨hl, hn, _⟩ := hgood t ht w hw
    obtain ⟨y, hy, hyj, he⟩ := hc w hl hn
    exact ⟨y, ⟨hy, hyj, he.symm ▸ hw⟩, he⟩
  refine ⟨d, ⟨⟨Q, hQ, S, fun _ _ hy => hy.1, ?_, ?_, ?_, ?_, ?_⟩⟩⟩
  · intro t
    have hh : (M.chart j '' S t).Finite := (finite_projectionFiber P t).subset (by
      rintro _ ⟨y, hy, rfl⟩
      exact hy.2.2)
    exact hh.of_finite_image (fun _ ha _ hb => eq_of_chart_eq ha.2.1 hb.2.1)
  · intro t ht
    obtain ⟨w, hw⟩ := nonempty_projectionFiber P t
    obtain ⟨y, hy, _⟩ := hrec t ht w hw
    exact ⟨y, hy⟩
  · obtain ⟨R, hR⟩ := Ideal.Quotient.mkₐ_surjective ℂ P.asIdeal (algebraMap (Pol d) (Coord P) Q)
    change coordMap P R = _ at hR
    have hn : R ∉ P.asIdeal := by
      intro ha
      have hz : coordMap P R = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ha
      rw [hR] at hz
      exact hQ (hi (hz.trans (map_zero f).symm))
    let B := {y | M.rep y j ≠ 0 → MvPolynomial.eval (M.chart j y) R = 0}
    have hb : ¬ (Y : Set X) ⊆ B := fun hh => hn ((M.mem_chartPrime j Y hj _).mpr hh)
    rw [← M.closure_diff (M.isClosed_chart_equation j R) hb]
    apply closure_mono
    apply preimage_mono
    rintro y ⟨hy, hy'⟩
    have hyj : M.rep y j ≠ 0 := fun he => hy' fun hh => (hh he).elim
    obtain ⟨g, hg⟩ := exists_character P (M.affinePiece_subset j Y hj ⟨y, hy, hyj, rfl⟩)
    obtain ⟨t, ht⟩ := exists_above (d := d) g
    refine ⟨t, fun he => hy' fun _ => ?_, hy, hyj, g, ht, hg⟩
    rw [← hg, eval_coordMap, hR, ht, he]
  · intro t ht N hn
    let W := {w | ∀ y, M.rep y j ≠ 0 → M.chart j y = w → N y}
    have hm (g : Coord P →ₐ[ℂ] ℂ) (hg : Above g t) : g ∘ coords P ∈ interior W := by
      obtain ⟨y, hy, he⟩ := hrec t ht _ ⟨g, hg, rfl⟩
      obtain ⟨U, hU, hh⟩ := (hn y hy).in_chart hy.2.1
      rw [he] at hU
      exact mem_interior_iff_mem_nhds.mpr (mem_of_superset hU fun _ hu z hz he' => hh _ hz (he'.symm ▸ hu))
    filter_upwards [upper_lift P isOpen_interior hm] with v hv y hy
    obtain ⟨g, hg, he⟩ := hy.2.2
    exact interior_subset (hv g hg) y hy.2.1 he.symm
  · intro t ht y hy
    obtain ⟨_, _, a, ha, he, hl⟩ := hgood t ht _ hy.2.2
    let g := fun v => if h : ∃ y ∈ S v, M.chart j y = a v then h.choose else y
    have hg : ∀ᶠ v in 𝓝 t, g v ∈ S v ∧ M.chart j (g v) = a v := by
      filter_upwards [Q.continuous_eval.continuousAt.eventually_ne ht, hl] with v hv hv'
      have h := hrec v hv _ hv'
      simp only [g, dif_pos h]
      exact h.choose_spec
    have hg₀ := hg.self_of_nhds
    have h₀ : g t = y := eq_of_chart_eq hg₀.1.2.1 hy.2.1 (hg₀.2.trans he)
    refine ⟨g, h₀, ?_, ?_, hg.mono fun _ hh => hh.1⟩
    · have hq : AnalyticAt ℂ (fun s => t + s) 0 := analyticAt_const.add analyticAt_id
      have htg : Tendsto (fun s => t + s) (𝓝 0) (𝓝 t) := by simpa using hq.continuousAt.tendsto
      have hz := htg.eventually hg
      exact ⟨j, hz.mono (fun _ h => h.1.2.1), (ha.comp_of_eq hq (add_zero t)).congr (hz.mono fun _ h => h.2.symm)⟩
    intro W hW
    obtain ⟨U, hU, hh⟩ := ((M.eventually_point_iff (g t) (· ∈ W)).mp hW).in_chart hg₀.1.2.1
    rw [hg₀.2] at hU
    change ∀ᶠ v in 𝓝 t, M.point (g v) ∈ W
    filter_upwards [hg, ha.continuousAt.preimage_mem_nhds hU] with v hv hv'
    exact hh _ hv.1.2.1 (hv.2.symm ▸ hv')

end ZilberPink.Coordinates.ProjectiveModel
