import ZilberPink.ImageMapSheet
import ZilberPink.ProjectedSheets

/-!
# Finite sheets of a compactly presented image

The central fiber is isolated. A small bounded neighborhood
therefore has no boundary over a smaller target ball. At a
regular value the compact parameter pieces reduce finitely
many local graph descriptions to a list of sheet germs.
-/

namespace ZilberPink.Coordinates.CompactImagePresentation

open Set Filter Function Metric ComplexGerms
open scoped Topology

variable {n k : ℕ} {S V : Set (Vec n)} {x : Vec n} {π : Vec n →L[ℂ] Vec k}
  {P : CompactImagePresentation S x k}

private theorem Good.exists_balls (h : P.Good π) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ IsCompact (S ∩ closure (ball x a)) ∧
      (∀ y ∈ S ∩ closure (ball x a), ∃ i, y ∈ (P.F i).f '' P.K i) ∧
      (∀ y ∈ S ∩ closure (ball x a), π y = π x → y = x) ∧
      ∀ y ∈ S ∩ closure (ball x a), π y ∈ closure (ball (π x) b) → y ∈ ball x a := by
  letI := P.finite
  obtain ⟨r, hr, hh⟩ := Metric.mem_nhds_iff.mp (P.covers.and h.isolates)
  let V := ball x (r / 2)
  have hV : closure V ⊆ ball x r := closure_ball_subset_closedBall.trans (closedBall_subset_ball (half_lt_self hr))
  have hx : x ∈ V := mem_ball_self (half_pos hr)
  let B := ⋃ i, (P.F i).f '' P.K i
  have hB : IsCompact B := isCompact_iUnion fun i => (P.compact i).image_of_continuousOn
    ((P.F i).analytic.continuousOn.mono (P.subset i))
  have he : S ∩ closure V = B ∩ closure V := by
    refine Subset.antisymm (fun y hy => ⟨mem_iUnion.mpr ((hh (hV hy.2)).1 hy.1), hy.2⟩) ?_
    intro y hy
    obtain ⟨i, t, ht, he⟩ := mem_iUnion.mp hy.1
    exact ⟨he ▸ P.maps i (P.subset i ht), hy.2⟩
  have hs : IsCompact (S ∩ closure V) := he.symm ▸ hB.inter_right isClosed_closure
  let D := π '' ((S ∩ closure V) \ V)
  have hd : IsClosed D := ((hs.inter_right isOpen_ball.isClosed_compl).image π.continuous).isClosed
  have hn : π x ∉ D := by
    rintro ⟨y, ⟨hy, hv⟩, he⟩
    exact hv (((hh (hV hy.2)).2 hy.1 he).symm ▸ hx)
  obtain ⟨s, hs', hd'⟩ := Metric.mem_nhds_iff.mp (hd.isOpen_compl.mem_nhds hn)
  refine ⟨r / 2, s / 2, half_pos hr, half_pos hs', hs, fun _ hy => (hh (hV hy.2)).1 hy.1,
    fun _ hy => (hh (hV hy.2)).2 hy.1, fun y hy hπ => ?_⟩
  by_contra hv
  exact hd' (closedBall_subset_ball (half_lt_self hs') (closure_ball_subset_closedBall hπ)) ⟨y, ⟨hy, hv⟩, rfl⟩

private def fiber (S V : Set (Vec n)) (π : Vec n →L[ℂ] Vec k) (u : Vec k) :=
  {y ∈ S ∩ V | π y = u}

private def hasSheets (S V : Set (Vec n)) (π : Vec n →L[ℂ] Vec k) (u : Vec k) : Prop :=
  ∃ L : Finset (Vec k → Vec n), (∀ g ∈ L, AnalyticAt ℂ g u) ∧
    ∀ᶠ v in 𝓝 u, fiber S V π v = (fun g => g v) '' (L : Set (Vec k → Vec n))

private theorem isOpen_hasSheets : IsOpen {u | hasSheets S V π u} := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro u ⟨L, ha, he⟩
  filter_upwards [(eventually_all_finset L).mpr (fun g hg => (ha g hg).eventually_analyticAt),
    eventually_eventually_nhds.mpr he] with v hv he
  exact ⟨L, hv, he⟩

private theorem sheets_on_compact (F : AnalyticImageMap n k) (K : Set (Vec F.d))
    (hK : IsCompact K) (hsub : K ⊆ F.U) (hmap : MapsTo F.f F.U S)
    {u : Vec k} (ho : IsOpen V) (hb : ∀ y ∈ S ∩ closure V, π y = u → y ∈ V)
    (hr : ∀ t ∈ K, π (F.f t) = u → Surjective (fderiv ℂ (π ∘ F.f) t)) :
    ∃ L : Finset (Vec k → Vec n),
      (∀ g ∈ L, AnalyticAt ℂ g u ∧ ∀ᶠ v in 𝓝 u, g v ∈ fiber S V π v) ∧
      ∀ᶠ v in 𝓝 u, ∀ t ∈ K, F.f t ∈ V → π (F.f t) = v → ∃ g ∈ L, g v = F.f t := by
  classical
  have h (t : K) : ∃ L : Finset (Vec k → Vec n),
      (∀ g ∈ L, AnalyticAt ℂ g u ∧ ∀ᶠ v in 𝓝 u, g v ∈ fiber S V π v) ∧
      ∀ᶠ p in 𝓝 (t.val, u), F.f p.1 ∈ V → π (F.f p.1) = p.2 → ∃ g ∈ L, g p.2 = F.f p.1 := by
    have ht := hsub t.property
    have hc : ContinuousAt (fun p : Vec F.d × Vec k => F.f p.1) (t.val, u) :=
      (F.analytic _ ht).continuousAt.comp_of_eq continuousAt_fst rfl
    by_cases hv : F.f t.val ∈ closure V
    swap
    · refine ⟨∅, by simp, ?_⟩
      filter_upwards [hc (isClosed_closure.isOpen_compl.mem_nhds hv)] with p hp hp'
      exact (hp (subset_closure hp')).elim
    by_cases he : π (F.f t.val) = u
    swap
    · refine ⟨∅, by simp, ?_⟩
      have hd : ContinuousAt (fun p : Vec F.d × Vec k => π (F.f p.1) - p.2) (t.val, u) :=
        (π.continuous.continuousAt.comp hc).sub continuousAt_snd
      filter_upwards [hd.eventually_ne (sub_ne_zero.mpr he)] with p hp _ he'
      exact (hp (sub_eq_zero.mpr he')).elim
    obtain ⟨g, hg, hg₀, hgs, hg'⟩ := F.exists_sheet π ht (hr _ t.property he)
    rw [he] at hg hg₀ hgs
    refine ⟨{g}, ?_, ?_⟩
    · simp only [Finset.mem_singleton, forall_eq]
      refine ⟨hg, ?_⟩
      have hV : g u ∈ V := hg₀.symm ▸ hb _ ⟨hmap ht, hv⟩ he
      filter_upwards [hgs, hg.continuousAt (ho.mem_nhds hV)] with v hv hv'
      exact ⟨⟨image_subset_iff.mpr hmap hv.1, hv'⟩, hv.2⟩
    filter_upwards [(continuous_fst.tendsto (t.val, u)).eventually hg'] with p hp _ he'
    exact ⟨g, Finset.mem_singleton_self _, he' ▸ hp⟩
  choose L hL he using h
  choose W hW O hO he using fun t => mem_nhds_prod_iff.mp (he t)
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨A, _, hA⟩ := isCompact_univ.elim_nhds_subcover (fun t : K => Subtype.val ⁻¹' W t)
    (fun t _ => continuous_subtype_val.continuousAt (hW t))
  refine ⟨A.biUnion L, ?_, ?_⟩
  · intro g hg
    obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp hg
    exact hL t g ht
  filter_upwards [(eventually_all_finset A).mpr (fun t _ => hO t)] with v hv t ht hm hp
  obtain ⟨s, hs, hs'⟩ := mem_iUnion₂.mp (hA (mem_univ (⟨t, ht⟩ : K)))
  obtain ⟨g, hg, he'⟩ := he s (show (t, v) ∈ W s ×ˢ O s from ⟨hs', hv _ hs⟩) hm hp
  exact ⟨g, Finset.mem_biUnion.mpr ⟨s, hs, hg⟩, he'⟩

/-- Critical values computed on the open parameter domains. -/
def criticalValues (P : CompactImagePresentation S x k) (π : Vec n →L[ℂ] Vec k) : Set (Vec k) :=
  ⋃ i, (π ∘ (P.F i).f) '' {t ∈ (P.F i).U | ¬ Surjective (fderiv ℂ (π ∘ (P.F i).f) t)}

private theorem thin_criticalValues : ThinImage (P.criticalValues π) := by
  letI := P.finite
  exact ThinImage.iUnion fun i => thinImage_critical_values (P.F i).isOpen
    (fun t ht => (π.analyticAt _).comp ((P.F i).analytic t ht))

private theorem hasSheets_of_regular (ho : IsOpen V)
    (hc : ∀ y ∈ S ∩ closure V, ∃ i, y ∈ (P.F i).f '' P.K i)
    {u : Vec k} (hb : ∀ y ∈ S ∩ closure V, π y = u → y ∈ V)
    (hu : u ∉ P.criticalValues π) : hasSheets S V π u := by
  classical
  letI := P.finite
  letI := Fintype.ofFinite P.I
  have hr (i) (t) (ht : t ∈ P.K i) (he : π ((P.F i).f t) = u) :
      Surjective (fderiv ℂ (π ∘ (P.F i).f) t) := by
    by_contra hn
    exact hu (mem_iUnion.mpr ⟨i, t, ⟨P.subset i ht, hn⟩, he⟩)
  choose L hL ht using fun i => sheets_on_compact (P.F i) (P.K i) (P.compact i) (P.subset i) (P.maps i) ho hb (hr i)
  let G := Finset.univ.biUnion L
  have hG (g) (hg : g ∈ G) : AnalyticAt ℂ g u ∧ ∀ᶠ v in 𝓝 u, g v ∈ fiber S V π v := by
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hg
    exact hL i g hi
  refine ⟨G, fun _ h => (hG _ h).1, ?_⟩
  filter_upwards [eventually_all.mpr ht, (eventually_all_finset G).mpr (fun g hg => (hG g hg).2)] with v hv hg
  apply Subset.antisymm
  · rintro y ⟨⟨hy, hy'⟩, he⟩
    obtain ⟨i, t, ht, rfl⟩ := hc y ⟨hy, subset_closure hy'⟩
    obtain ⟨g, hg, he⟩ := hv i t ht hy' he
    exact ⟨g, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hg⟩, he⟩
  · rintro _ ⟨g, hg', rfl⟩
    exact hg g hg'

private theorem Good.dense_preimage (h : P.Good π) {U E : Set (Vec k)}
    (ho : IsOpen U) (hv : IsOpen V) (he : IsMeagre E)
    (hc : ∀ y ∈ S ∩ closure V, ∃ i, y ∈ (P.F i).f '' P.K i) :
    ∀ y ∈ S ∩ V, π y ∈ U → y ∈ closure ((S ∩ V) ∩ π ⁻¹' (U \ E)) := by
  intro y hy hy'
  obtain ⟨i, t, ht, rfl⟩ := hc y ⟨hy.1, subset_closure hy.2⟩
  have ht' := P.subset i ht
  let F := P.F i
  rw [_root_.mem_closure_iff]
  intro O hO hm
  let A := O ∩ V ∩ π ⁻¹' U
  have hA : IsOpen A := (hO.inter hv).inter (ho.preimage π.continuous)
  have hn : ∀ᶠ s in 𝓝 t, s ∈ F.U ∧ F.f s ∈ A :=
    (F.isOpen.eventually_mem ht').and ((F.analytic t ht').continuousAt (hA.mem_nhds ⟨⟨hm, hy.2⟩, hy'⟩))
  obtain ⟨s, hs, hs', hm⟩ := ((h.full i t ht').and_eventually hn).exists
  have hf := F.analytic s hs'
  have hh := ((π.analyticAt _).comp hf).hasStrictFDerivAt.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr hs)
  have hd : ∃ᶠ v in 𝓝 ((π ∘ F.f) s), v ∉ E :=
    mem_closure_iff_frequently.mp ((dense_of_mem_residual he) _)
  rw [← hh, frequently_map] at hd
  obtain ⟨w, hw, hw', ⟨hwO, hwV⟩, hwU⟩ := (hd.and_eventually
    ((F.isOpen.eventually_mem hs').and (hf.continuousAt (hA.mem_nhds hm)))).exists
  exact ⟨_, hwO, ⟨P.maps i hw', hwV⟩, hwU, hw⟩

/-- The exceptional set can be restricted to the closed locus
where a finite list of holomorphic graphs is unavailable. -/
theorem Good.exists_sheets_cover (h : P.Good π) :
    ∃ A : ProjectedSheets S x π, A.T = P.criticalValues π ∧
      ∀ y ∈ S ∩ closure A.V, ∃ i, y ∈ (P.F i).f '' P.K i := by
  obtain ⟨a, b, ha, hb, hc, hcov, hi, hn⟩ := h.exists_balls
  let U := ball (π x) b
  let V := ball x a
  let E := closure U \ {u | hasSheets S V π u}
  have he : IsClosed E := isClosed_closure.inter isOpen_hasSheets.isClosed_compl
  have ht : ThinImage (P.criticalValues π) := thin_criticalValues
  have hs : E ⊆ P.criticalValues π := by
    intro u hu
    by_contra hreg
    exact hu.2 (hasSheets_of_regular isOpen_ball hcov (fun y hy h => hn y hy (h.symm ▸ hu.1)) hreg)
  have ho : IsOpen (U \ E) := isOpen_ball.inter he.isOpen_compl
  have hp := ht.isPreconnected_diff hs ho (convex_ball _ _)
  have hh (u) (hu : u ∈ U \ E) : hasSheets S V π u := by
    by_contra hn
    exact hu.2 ⟨subset_closure hu.1, hn⟩
  obtain ⟨N, G, hG⟩ := exists_sheetAssembly ho hp hh
  exact ⟨{
    U := U
    V := V
    E := E
    T := P.criticalValues π
    open_U := isOpen_ball
    convex_U := convex_ball _ _
    center_U := mem_ball_self hb
    open_V := isOpen_ball
    center_V := mem_ball_self ha
    bounded_V := isBounded_ball
    compact := hc
    no_boundary := fun y hy hu => hn y hy (subset_closure hu)
    isolates := fun y hy => hi y ⟨hy.1, subset_closure hy.2⟩
    closed_E := he
    thin := ht
    subset_thin := hs
    open_diff := ho
    connected_diff := hp
    dense := h.dense_preimage isOpen_ball isOpen_ball (ht.meagre.mono hs) hcov
    N := N
    G := G
    assembly := hG }, rfl, hcov⟩

theorem Good.exists_sheets (h : P.Good π) : Nonempty (ProjectedSheets S x π) :=
  let ⟨A, _⟩ := h.exists_sheets_cover
  ⟨A⟩

end ZilberPink.Coordinates.CompactImagePresentation
