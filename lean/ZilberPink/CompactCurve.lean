import Mathlib.Analysis.Analytic.IsolatedZeros
import ZilberPink.AnalyticCover
import ZilberPink.AnalyticZeroSet
import ZilberPink.ProjectiveCompact

/-!
# Algebraicity of analytic subsets on compact curves

Local analytic equations continue along connected parametrizations and
their overlaps. In one complex dimension isolated zeros leave only two
possibilities locally. Either the set contains a neighborhood, or it
meets a neighborhood in at most its center. On a connected compact
smooth curve a proper analytic subset is therefore finite.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set Filter
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n d : ℕ} {M : ProjectiveModel X n}
  {A Y : Set X} {f : Vec d → X} {U : Set (Vec d)}

/-- Membership on a neighborhood propagates over a connected plot. -/
theorem PlotAnalyticSet.continue_on (hA : M.PlotAnalyticSet A) (hc : IsPreconnected U)
    (hf : ∀ t ∈ U, M.Plot (fun v => f (t + v)))
    {x : Vec d} (hx : x ∈ U) (hAx : ∀ᶠ t in 𝓝 x, f t ∈ A) : MapsTo f U A := by
  let P := fun t : U => ∀ᶠ y in 𝓝 (t : Vec d), f y ∈ A
  have hl : IsLocallyConstant P := by
    apply (IsLocallyConstant.iff_eventually_eq P).mpr
    intro t
    obtain ⟨F, ha, he⟩ := hA (hf t t.property)
    let q := fun v : Vec d => v - (t : Vec d)
    have hq : AnalyticAt ℂ q t := analyticAt_id.sub analyticAt_const
    have hq0 : q t = 0 := sub_self _
    have ht : Tendsto q (𝓝 (t : Vec d)) (𝓝 0) := by
      simpa only [hq0] using hq.continuousAt.tendsto
    have he' : ∀ᶠ y in 𝓝 (t : Vec d), (f y ∈ A ↔ ∀ g ∈ F, (g ∘ q) y = 0) := by
      simpa [q] using ht.eventually he
    have ha' : ∀ᶠ y in 𝓝 (t : Vec d), ∀ g ∈ F, AnalyticAt ℂ (g ∘ q) y :=
      (eventually_all_finset F).mpr fun g hg => ((ha g hg).comp_of_eq hq hq0).eventually_analyticAt
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp (he'.and ha')
    let B := Metric.ball (t : Vec d) ε
    have hh (s : U) (hs : (s : Vec d) ∈ B) : P s ↔ MapsTo f B A := by
      constructor
      · intro h y hy
        apply (hb hy).1.mpr
        intro g hg
        have hz : g ∘ q =ᶠ[𝓝 (s : Vec d)] 0 := by
          filter_upwards [Metric.isOpen_ball.mem_nhds hs, h] with z hB hAz
          exact (hb hB).1.mp hAz g hg
        have hg' : AnalyticOnNhd ℂ (g ∘ q) B := fun _ hB => (hb hB).2 g hg
        exact hg'.eqOn_zero_of_preconnected_of_eventuallyEq_zero
          (Metric.isConnected_ball hε).isPreconnected hs hz hy
      · intro h
        exact Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hs) (fun _ h' => h h')
    have htB : (t : Vec d) ∈ B := Metric.mem_ball_self hε
    filter_upwards [(Metric.isOpen_ball.preimage continuous_subtype_val).mem_nhds htB] with s hs
    exact propext ((hh s hs).trans (hh t htB).symm)
  letI : PreconnectedSpace U := Subtype.preconnectedSpace hc
  intro t ht
  have hp : P ⟨t, ht⟩ := (hl.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨t, ht⟩) ▸ hAx
  exact hp.self_of_nhds

/-- A classical neighborhood of a point of an analytically covered
subset suffices to force inclusion of the entire subset. -/
theorem PlotAnalyticSet.subset_of_near (hA : M.PlotAnalyticSet A)
    (hc : AnalyticCover M Y) {x : X} (hx : x ∈ Y) (hn : M.Near x (· ∈ A)) : Y ⊆ A := by
  obtain ⟨C, ha⟩ := hc
  obtain ⟨i, u, hu, rfl⟩ := C.covers hx
  let good := fun j => MapsTo (C.chart j).f (C.chart j).U A
  have hi : good i := by
    apply hA.continue_on (ha i).2.1.isPreconnected (ha i).2.2 hu
    have hv : ∀ᶠ v in 𝓝 (0 : Vec (C.chart i).d), (C.chart i).f (u + v) ∈ A :=
      ((ha i).2.2 u hu).eventually_of_near (P := (· ∈ A)) (by simpa using hn)
    have ht : Tendsto (fun y => y - u) (𝓝 u) (𝓝 0) := by
      simpa using (continuous_id.sub continuous_const :
        Continuous (fun y : Vec (C.chart i).d => y - u)).tendsto u
    simpa using ht.eventually hv
  have edge (j k : C.index) (e : (C.chart j).overlaps (C.chart k)) (hk : good k) : good j := by
    obtain ⟨T, hT, ⟨z, hz⟩, hs⟩ := e
    apply hA.continue_on (ha j).2.1.isPreconnected (ha j).2.2 z.property
    filter_upwards [((ha j).1.isOpenMap_subtype_val T hT).mem_nhds ⟨z, hz, rfl⟩] with y hy
    obtain ⟨t, ht, rfl⟩ := hy
    obtain ⟨v, hv, he⟩ := hs t ht
    rw [← he]
    exact hk hv
  have path (j k : C.index) : good k → good j := by
    have hp := C.connected j k
    induction hp with
    | refl => exact id
    | tail _ e ih => exact fun hk => ih (edge _ _ e hk)
  intro y hy
  obtain ⟨j, t, ht, rfl⟩ := C.covers hy
  exact path j i hi ht

/-- For a single plot coordinate use the scalar isolated-zeros theorem. -/
private theorem isolated_or_zero {g : Vec 1 → ℂ} (hg : AnalyticAt ℂ g 0) :
    (∀ᶠ t in 𝓝 (0 : Vec 1), g t = 0 → t = 0) ∨ (∀ᶠ t in 𝓝 (0 : Vec 1), g t = 0) := by
  let q : ℂ → Vec 1 := fun z _ => z
  have hq : AnalyticAt ℂ q 0 := analyticAt_pi_iff.mpr fun _ => analyticAt_id
  have hq0 : q 0 = 0 := rfl
  have hr (t : Vec 1) : q (t 0) = t := funext fun i => congrArg t (Subsingleton.elim 0 i)
  have ht : Tendsto (fun t : Vec 1 => t 0) (𝓝 0) (𝓝 0) := (continuous_apply 0).tendsto _
  rcases (hg.comp_of_eq hq hq0).eventually_eq_zero_or_eventually_ne_zero with h | h
  · right
    simpa only [Function.comp_apply, hr] using ht.eventually h
  · left
    filter_upwards [ht.eventually (eventually_nhdsWithin_iff.mp h)] with t h'
    intro hz
    have he : t 0 = 0 := by
      by_contra hn
      apply h' hn
      simpa only [Function.comp_apply, hr] using hz
    rw [← hr t, he, hq0]

/-- Local parameters recover nearby points, so a neighborhood property
of the local plot holds in a classical neighborhood on the base. -/
theorem LocalPlot.near_of_eventually {x : X} (L : M.LocalPlot Set.univ x d)
    {P : X → Prop} (h : ∀ᶠ t in 𝓝 (0 : Vec d), P (L.g t)) : M.Near x P := by
  have hj := (L.recovers.self (Set.mem_univ x)).1
  obtain ⟨V, hV, hr⟩ := L.recovers.in_chart hj
  have ht : Tendsto L.q (𝓝 (M.chart L.j x)) (𝓝 0) := by
    simpa only [L.origin] using L.analytic.continuousAt.tendsto
  refine ⟨L.j, hj, _, Filter.inter_mem hV (ht.eventually h), ?_⟩
  intro y hy h'
  have he := (hr y hy h'.1 (Set.mem_univ y)).2
  exact he ▸ h'.2

/-- Local dichotomy in one complex dimension. -/
theorem PlotAnalyticSet.near_or_isolated (hA : M.PlotAnalyticSet A)
    (hs : M.SmoothOfDim 1) (x : X) :
    M.Near x (· ∈ A) ∨ M.Near x (fun y => y ∈ A → y = x) := by
  classical
  obtain ⟨L⟩ := hs.exists_local_plot x
  obtain ⟨F, ha, he⟩ := hA L.plot
  by_cases h : ∃ g ∈ F, ∀ᶠ t in 𝓝 (0 : Vec 1), g t = 0 → t = 0
  · right
    obtain ⟨g, hg, hi⟩ := h
    apply L.near_of_eventually
    filter_upwards [he, hi] with t ht hti hmem
    rw [hti (ht.mp hmem g hg), L.center]
  · left
    have hz : ∀ᶠ t in 𝓝 (0 : Vec 1), ∀ g ∈ F, g t = 0 :=
      (eventually_all_finset F).mpr fun g hg =>
        (isolated_or_zero (ha g hg)).resolve_left (fun hi => h ⟨g, hg, hi⟩)
    apply L.near_of_eventually
    filter_upwards [he, hz] with t ht htz
    exact ht.mpr htz

/-- A proper analytic subset of a connected compact smooth curve is finite. -/
theorem PlotAnalyticSet.finite_of_compact_curve (hA : M.PlotAnalyticSet A)
    (hs : M.SmoothOfDim 1) (hc : AnalyticCover M Set.univ) (hk : M.ClassicallyCompact)
    (hne : A ≠ Set.univ) : A.Finite := by
  let V := fun x : X => {y | y ∈ A → y = x}
  have hv (x : X) : M.Near x (· ∈ V x) := by
    rcases hA.near_or_isolated hs x with h | h
    · exact (hne (Set.univ_subset_iff.mp (hA.subset_of_near hc (Set.mem_univ x) h))).elim
    · exact h
  obtain ⟨F, hF⟩ := hk V hv
  apply F.finite_toSet.subset
  intro x hx
  obtain ⟨y, hy, he⟩ := hF x
  rwa [he hx]

/-- Finiteness in the proper case gives Zariski closedness. -/
theorem PlotAnalyticSet.isClosed_of_compact_curve (hA : M.PlotAnalyticSet A)
    (hs : M.SmoothOfDim 1) (hc : AnalyticCover M Set.univ) (hk : M.ClassicallyCompact) :
    IsClosed A := by
  by_cases he : A = Set.univ
  · rw [he]
    exact isClosed_univ
  letI := M.t1
  exact (hA.finite_of_compact_curve hs hc hk he).isClosed

end ZilberPink.Coordinates.ProjectiveModel
