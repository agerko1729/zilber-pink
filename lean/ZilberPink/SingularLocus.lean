import ZilberPink.CoordinateSingular
import ZilberPink.RegularChart
import ZilberPink.RegularProjection
import ZilberPink.ZariskiDensity

/-!
# Zariski closedness of the analytic singular locus of a model

Regularity is equivalent to injectivity of a linear projection
to a space of the dimension of the model on a neighborhood in
a projective chart. The regular set is a union of Zariski opens.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open ComplexGerms Filter Set
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n d : ℕ}
  (M : ProjectiveModel X n) {j : Fin n} {x : X}

private theorem affinePiece_zerosAt (hx : M.rep x j ≠ 0) :
    ZerosAt (M.affinePiece j (whole X)) (M.chart j x) := by
  classical
  have hj : ∃ x ∈ (whole X : Set X), M.rep x j ≠ 0 := ⟨x, mem_univ _, hx⟩
  let P := M.chartPrime j (whole X) hj
  obtain ⟨F, hF⟩ : P.asIdeal.FG := IsNoetherian.noetherian _
  let g := fun p (w : Vec n) => MvPolynomial.eval w p
  have ha : ZerosAt (PrimeChart.locus P) (M.chart j x) := by
    refine ⟨F.image g, ?_, Eventually.of_forall fun w => ?_⟩
    · rintro _ hf
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hf
      exact AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp analyticAt_id) p
    · simp only [Finset.forall_mem_image]
      let K := RingHom.ker (MvPolynomial.eval w)
      change P.asIdeal ≤ K ↔ (F : Set (MvPolynomial (Fin n) ℂ)) ⊆ K
      rw [← Ideal.span_le, hF]
  apply ha.congr
  filter_upwards [M.eventually_affinePiece j (whole X) hj hx] with v hv
  exact ⟨hv, fun h => M.affinePiece_subset j (whole X) hj h⟩

private theorem immersive_germs_near (hx : M.rep x j ≠ 0)
    {U : Set (Vec n)} (hU : U ∈ 𝓝 (M.chart j x)) :
    ∃ g : Vec (Order.height (whole X)).toNat → Vec n, AnalyticAt ℂ g 0 ∧
      Function.Injective (fderiv ℂ g 0) ∧ ∀ᶠ t in 𝓝 0, g t ∈ M.affinePiece j (whole X) ∩ U := by
  obtain ⟨D, hD, hn, hreg⟩ := M.generic_immersedPlot (whole X)
  have hc : M.point x ∈ closure (M.value ⁻¹' ((whole X : Set X) \ D)) := by
    rw [M.closure_diff hD hn]
    exact mem_univ _
  have hu : M.Near x (fun y => M.rep y j ≠ 0 ∧ M.chart j y ∈ interior U) :=
    ⟨j, hx, interior U, isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hU),
      fun _ h h' => ⟨h, h'⟩⟩
  obtain ⟨y, hy, hj, hv⟩ := ((mem_closure_iff_frequently.mp hc).and_eventually
    ((M.eventually_point_iff x (fun y => M.rep (M.value y) j ≠ 0 ∧
      M.chart j (M.value y) ∈ interior U)).mpr hu)).exists
  obtain ⟨P⟩ := hreg (M.value y) hy.1 hy.2
  have hj₀ : M.rep (P.g 0) j ≠ 0 := by rwa [P.center]
  refine ⟨M.chart j ∘ P.g, P.plot.analytic_chart hj₀, P.injective_chart hj, ?_⟩
  apply P.plot.eventually_of_near (P := fun v => M.chart j v ∈ M.affinePiece j (whole X) ∩ U)
  rw [P.center]
  exact ⟨j, hj, U, mem_interior_iff_mem_nhds.mp hv, fun v h h' => ⟨⟨v, mem_univ _, h, rfl⟩, h'⟩⟩

theorem immersedPlot_of_regularProjection {π : Vec n →L[ℂ] Vec (Order.height (whole X)).toNat}
    (h : x ∈ M.regularProjection j π) :
    Nonempty (M.ImmersedPlot (whole X) x (Order.height (whole X)).toNat) := by
  classical
  let d := (Order.height (whole X)).toNat
  obtain ⟨hx, U, hU, hi⟩ := h
  let w := M.chart j x
  let A := M.affinePiece j (whole X) ∩ U
  have ha : ZerosAt A w := (M.affinePiece_zerosAt hx).congr (by
    filter_upwards [hU] with y hy
    exact ⟨fun h => ⟨h, hy⟩, And.left⟩)
  have hm : w ∈ A := ⟨⟨x, mem_univ _, hx, rfl⟩, mem_of_mem_nhds hU⟩
  have hd (W : Set (Vec n)) (hW : W ∈ 𝓝 w) :
      ∃ g : Vec d → Vec n, AnalyticAt ℂ g 0 ∧
        Function.Injective (fderiv ℂ g 0) ∧ ∀ᶠ t in 𝓝 0, g t ∈ A ∩ W := by
    simpa only [A, inter_assoc] using M.immersive_germs_near hx (inter_mem hU hW)
  obtain ⟨s, hs, hsw, he⟩ := exists_section_of_injOn ha hm hi hd
  let g := fun t : Vec d => s (π w + t)
  have htr : AnalyticAt ℂ (fun t : Vec d => π w + t) 0 := analyticAt_const.add analyticAt_id
  have hg : AnalyticAt ℂ g 0 := hs.comp_of_eq htr (add_zero _)
  have hg₀ : g 0 = w := by simp [g, hsw]
  have hz : ∀ᶠ t in 𝓝 0, g t ∈ A ∧ π (g t) = π w + t := by
    have ht : Tendsto (fun t : Vec d => π w + t) (𝓝 0) (𝓝 (π w)) := by
      simpa only [add_zero] using htr.continuousAt.tendsto
    exact ht.eventually he
  let q := fun v : Vec n => π v - π w
  have hq : AnalyticAt ℂ q w := (π.analyticAt _).sub analyticAt_const
  apply M.immersedPlot_of_regularAt hx
  refine ⟨g, q, hg, hq, hg₀, ?_, ?_⟩
  · filter_upwards [hz] with t ht
    exact ⟨ht.1.1, by simp [q, ht.2]⟩
  · filter_upwards [hU, (π.continuous.tendsto w).eventually he] with v hv he hv'
    change s (π w + (π v - π w)) = v
    rw [add_sub_cancel]
    exact hi he.1 ⟨hv', hv⟩ he.2

theorem exists_regularProjection (P : M.ImmersedPlot (whole X) x d) :
    ∃ π : Vec n →L[ℂ] Vec d, x ∈ M.regularProjection P.j π := by
  obtain ⟨π, U, hU, hi⟩ :=
    exists_injective_projection (P.plot.analytic_chart P.chart.self_of_nhds) P.immersed
  have hx : M.rep x P.j ≠ 0 := by simpa only [P.center] using P.chart.self_of_nhds
  obtain ⟨W, hW, hw⟩ := P.recovers.in_chart hx
  have ht : Tendsto P.q (𝓝 (M.chart P.j x)) (𝓝 0) := by
    simpa only [P.origin] using P.analytic.continuousAt.tendsto
  refine ⟨π, hx, W ∩ P.q ⁻¹' U, inter_mem hW (ht hU), ?_⟩
  rintro _ ⟨⟨y, hy, hyj, rfl⟩, hyw, hyu⟩ _ ⟨⟨z, hz, hzj, rfl⟩, hzw, hzu⟩ he
  have hey := (hw y hyj hyw hy).2
  have hez := (hw z hzj hzw hz).2
  have h : P.q (M.chart P.j y) = P.q (M.chart P.j z) := by
    apply hi hyu hzu
    simpa only [Function.comp_apply, hey, hez] using he
  exact congrArg (M.chart P.j) (hey.symm.trans ((congrArg P.g h).trans hez))

theorem notMem_coordinateSingular_iff :
    x ∉ M.coordinateSingular ↔ ∃ (j : Fin n) (π : Vec n →L[ℂ] Vec (Order.height (whole X)).toNat),
      x ∈ M.regularProjection j π := by
  constructor
  · intro h
    obtain ⟨P⟩ := not_not.mp h
    obtain ⟨π, hπ⟩ := M.exists_regularProjection P
    exact ⟨P.j, π, hπ⟩
  · rintro ⟨_, _, h⟩ hn
    exact hn (M.immersedPlot_of_regularProjection h)

/-- The analytic singular locus of any irreducible model is Zariski
closed. There is no compactness assumption on the model. -/
theorem isClosed_coordinateSingular : IsClosed M.coordinateSingular := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨j, π, hπ⟩ := M.notMem_coordinateSingular_iff.mp hx
  exact mem_of_superset ((M.isOpen_regularProjection j π).mem_nhds hπ)
    (fun _ h => M.notMem_coordinateSingular_iff.mpr ⟨j, π, h⟩)

/-- The parameter dimension of any immersive local chart agrees
with the dimension from chains of irreducible closed subsets. -/
theorem immersedPlot_dimension (P : M.ImmersedPlot (whole X) x d) :
    d = (Order.height (whole X)).toNat := by
  let f := M.chart P.j ∘ P.g
  have hf : AnalyticAt ℂ f 0 := P.plot.analytic_chart P.chart.self_of_nhds
  have hle := M.immersion_dim_le (M.height_lt_top (whole X)) P.lands P.chart hf P.immersed
  change (d : ℤ) ≤ (Order.height (whole X)).toNat at hle
  have hx : M.rep x P.j ≠ 0 := by simpa only [P.center] using P.chart.self_of_nhds
  obtain ⟨W, hW, hw⟩ := P.recovers.in_chart hx
  have ht : Tendsto P.q (𝓝 (M.chart P.j x)) (𝓝 0) := by
    simpa only [P.origin] using P.analytic.continuousAt.tendsto
  obtain ⟨g, hg, hi, he⟩ := M.immersive_germs_near hx
    (inter_mem hW (P.analytic.eventually_analyticAt.and (ht.eventually hf.eventually_analyticAt)))
  have hh := he.self_of_nhds.2.2
  have hq : AnalyticAt ℂ (P.q ∘ g) 0 := hh.1.comp hg
  have hfac : f ∘ (P.q ∘ g) =ᶠ[𝓝 0] g := by
    filter_upwards [he] with t ht
    obtain ⟨⟨y, hy, hyj, he⟩, hw', _⟩ := ht
    change M.chart P.j (P.g (P.q (g t))) = g t
    rw [← he, (hw y hyj (he.symm ▸ hw') hy).2]
  have hinj : Function.Injective (fderiv ℂ (P.q ∘ g) 0).toLinearMap := by
    rw [← hfac.fderiv_eq, fderiv_comp 0 hh.2.differentiableAt hq.differentiableAt] at hi
    exact fun _ _ h => hi (congrArg (fderiv ℂ f (P.q (g 0))) h)
  have hge := LinearMap.finrank_le_finrank_of_injective hinj
  simp only [Vec, Module.finrank_pi, Fintype.card_fin] at hge
  omega

theorem mem_coordinateSingular_iff :
    x ∈ M.coordinateSingular ↔ ¬ ∃ d, Nonempty (M.ImmersedPlot (whole X) x d) := by
  constructor
  · rintro h ⟨d, ⟨P⟩⟩
    have he := M.immersedPlot_dimension P
    subst d
    exact h ⟨P⟩
  · exact fun h hp => h ⟨_, hp⟩

end ZilberPink.Coordinates.ProjectiveModel
