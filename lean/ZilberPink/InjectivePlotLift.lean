import ZilberPink.AnalyticGraph
import ZilberPink.CompactArcs
import ZilberPink.AffinePiece
import ZilberPink.AAICharts

/-!
# Lifting a plot along a locally injective regular map

The graph of a continuous germ of a lift has local
holomorphic equations. Projection of that graph gives
a holomorphic inverse, including at singular points.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open ComplexGerms Filter Set Function
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ}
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

variable {M} {Y : Type} [TopologicalSpace Y] {m d : ℕ} {N : ProjectiveModel Y m} {f : X → Y}

theorem RegularInCharts.plot_of_injective_lift (hf : M.RegularInCharts N f)
    {g : Vec d → X} (hc : ContinuousAt (M.point ∘ g) 0) (hp : N.Plot (f ∘ g))
    {U : Set M.Points} (hu : U ∈ 𝓝 (M.point (g 0))) (hi : InjOn hf.onPoints U) : M.Plot g := by
  let x := g 0
  obtain ⟨i,j,F,hx,ha,he⟩ := hf.holomorphicInCharts x
  let k := M.chart i ∘ g
  let l := N.chart j ∘ (f ∘ g)
  have hl : AnalyticAt ℂ l 0 := hp.analytic_chart he.self.1
  have hk : ContinuousAt k 0 := (M.continuousAt_chart hx).comp_of_eq hc rfl
  have hh : M.Near x (fun y => M.point y ∈ U ∧ N.rep (f y) j ≠ 0 ∧ N.chart j (f y) = F (M.chart i y)) :=
    ((M.eventually_point_iff x U).mp hu).and he
  obtain ⟨T,hT,ht⟩ := hh.in_chart hx
  have hv : ∀ᶠ t in 𝓝 0, M.rep (g t) i ≠ 0 ∧ k t ∈ T := by
    have hn : M.Near x (fun y => M.rep y i ≠ 0 ∧ M.chart i y ∈ T) := ⟨i,hx,T,hT,fun _ h h' => ⟨h,h'⟩⟩
    exact hc.eventually ((M.eventually_point_iff x (fun y => M.rep (M.value y) i ≠ 0 ∧
      M.chart i (M.value y) ∈ T)).mpr hn)
  let S := {p : Vec d × Vec n | k p.1 = p.2}
  let H := fun p : Vec d × Vec n => l p.1 - F p.2
  have hH : AnalyticAt ℂ H (0,k 0) :=
    (hl.comp_of_eq analyticAt_fst rfl).sub (ha.comp_of_eq analyticAt_snd rfl)
  have hs : ZerosAt S (0,k 0) := by
    have h₁ : ZerosAt (Prod.snd ⁻¹' M.affinePiece i (whole X)) ((0 : Vec d),k 0) :=
      (M.affinePiece_zerosAt hx).preimage analyticAt_snd rfl
    have h₂ : ZerosAt (H ⁻¹' {0}) (0,k 0) := (ZerosAt.singleton _ _).preimage hH rfl
    apply (h₁.inter h₂).congr
    filter_upwards [(continuous_fst.tendsto (0,k 0)).eventually hv,
      (continuous_snd.tendsto ((0 : Vec d),k 0)).eventually hT] with p h₃ h₄
    obtain ⟨t,v⟩ := p
    obtain ⟨hU,hj,hf'⟩ := ht (g t) h₃.1 h₃.2
    change (v ∈ M.affinePiece i (whole X) ∧ l t - F v = 0) ↔ k t = v
    rw [sub_eq_zero]
    constructor
    · rintro ⟨⟨y,_,hy,rfl⟩,hy'⟩
      obtain ⟨hyu,hyj,hyy⟩ := ht y hy h₄
      have hfy := N.eq_of_chart_eq hj hyj (hy'.trans hyy.symm)
      have hg : g t = y := hi hU hyu (congrArg N.point hfy)
      exact congrArg (M.chart i) hg
    rintro rfl
    exact ⟨⟨g t,mem_univ _,h₃.1,rfl⟩,hf'⟩
  have hin : InjOn Prod.fst S := by
    intro p h₁ q h₂ h₃
    exact Prod.ext h₃ (h₁.symm.trans ((congrArg k h₃).trans h₂))
  obtain ⟨q,hq,_,hq'⟩ := exists_analytic_graph hs rfl hin fun W _ hW =>
    ((continuousAt_id.prodMk hk).eventually hW).mono fun _ h => h rfl
  exact ⟨i,hv.mono (fun _ h => h.1),hq.congr (hq'.mono fun _ h => h.symm)⟩

theorem RegularInCharts.exists_directImageCharts [IrreducibleSpace Y] (hf : M.RegularInCharts N f)
    (hc : IsCoveringMap hf.onPoints) (x : N.Points) (hh : (hf.onPoints ⁻¹' {x}).Finite) :
    ∃ q, Nonempty (DirectImage.Charts hf q) := by
  letI := N.pathConnected_points
  obtain ⟨q,⟨T⟩⟩ := DirectImage.exists_sheets hc x hh
  refine ⟨q,⟨⟨hc,T,?_⟩⟩⟩
  intro d g hg hp
  obtain ⟨U,hu,hi⟩ := isLocallyInjective_iff_nhds.mp hc.isLocalHomeomorph.isLocallyInjective (M.point (g 0))
  exact hf.plot_of_injective_lift hg hp hu hi

end ZilberPink.Coordinates.ProjectiveModel
