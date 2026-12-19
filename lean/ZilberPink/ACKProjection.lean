import ZilberPink.ACKDisk
import ZilberPink.AAGCurveProjection
import ZilberPink.ZNCurve

/-!
# Holomorphic branches of a finite curve projection

Over a local parameter avoiding the omitted values
away from the center, the branches are holomorphic on
a punctured disk after a common power substitution.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set Filter Energy.Hermitian Energy.Hermitian.EndCover PuncturedLine
open scoped Topology

variable {T X : Type} [TopologicalSpace T] [TopologicalSpace X] {n m : ℕ}
    {N : ProjectiveModel T n} {M : ProjectiveModel X m} {P : Finset ℂ}

theorem RegularInCharts.holomorphicCurveAt {f : T → X} (hf : N.RegularInCharts M f)
    {g : ℂ → T} {x : ℂ} (hg : N.HolomorphicCurveAt g x) : M.HolomorphicCurveAt (f ∘ g) x := by
  have h : M.Plot ((f ∘ g) ∘ PuncturedLine.center x) := hf.preservesPlots hg.plot
  obtain ⟨j,hj,ha⟩ := h
  refine ⟨j,?_,?_⟩
  · simpa only [Function.comp_apply,center_offset] using (tendsto_offset x).eventually hj
  simpa only [Function.comp_def,center_offset] using ha.comp_of_eq (analytic_offset x) (offset_self x)

namespace CurveProjection

variable (G : N.CurveProjection P)

theorem holomorphicCurveAt_of_lift {s : ℂ → T} {z : ℂ} (hc : ContinuousAt (N.point ∘ s) z)
    (ha : AnalyticAt ℂ (AffineLine.coord ∘ G.f ∘ s) z) : N.HolomorphicCurveAt s z := by
  obtain ⟨b,hb,hl⟩ := G.local_form (s z)
  have he := (N.eventually_point_iff (s z) (fun v =>
    N.chart G.j (N.value v) = b (AffineLine.coord (G.f (N.value v))))).mpr hl
  exact ⟨G.j,.of_forall (fun t => G.coord_ne _),
    (hb.comp_of_eq ha rfl).congr ((hc.eventually he).mono fun _ h => h.symm)⟩

theorem finite_fiber (t : ℂ) : {y | AffineLine.coord (G.f y) = t}.Finite := by
  by_cases h : t ∈ P
  · exact finite_empty.subset (fun _ hy => (AffineLine.coord_notMem _ (hy.symm ▸ h)).elim)
  apply ((G.finite ((AffineLine.model P).point (AffineLine.of t h))).image N.value).subset
  intro y hy
  have he : G.f y = AffineLine.of t h := AffineLine.coord_injective hy
  exact ⟨N.point y,congrArg (AffineLine.model P).point he,rfl⟩

theorem exists_branches_over {g : ℂ → ℂ} {p : ℂ} (hg : ∀ᶠ t in 𝓝[≠] p, AnalyticAt ℂ g t ∧ g t ∉ P) :
    ∃ (I : Type) (_ : Finite I) (F : I → ℂ → T) (A : ℂ → ℂ),
      AnalyticAt ℂ A 0 ∧ A 0 = p ∧
      (∀ i t, t ∈ finiteEnd 0 1 → AffineLine.coord (G.f (F i t)) = g (A t)) ∧
      (∀ i t, t ∈ finiteEnd 0 1 → N.HolomorphicCurveAt (F i) t) ∧
      ∀ U ∈ 𝓝[≠] (0 : ℂ), ∀ᶠ t in 𝓝[≠] p, ∀ y : T, AffineLine.coord (G.f y) = g t →
        ∃ i, ∃ u ∈ U, F i u = y := by
  classical
  obtain ⟨R,hR,hU⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp hg)
  have hh (t) (ht : t ∈ finiteEnd p R) : AnalyticAt ℂ g t ∧ g t ∉ P :=
    hU (by simpa only [Metric.mem_ball,dist_eq_norm] using ht.2) (sub_ne_zero.mp (norm_pos_iff.mp ht.1))
  obtain ⟨q,hq⟩ := (hg.mono fun _ h => h.2).exists
  let a : ℂ → PathCover.punctured P := fun t => if h : g t ∉ P then ⟨g t,h⟩ else ⟨g q,hq⟩
  have he (t) (ht : t ∈ finiteEnd p R) : (a t).val = g t := by simp [a,(hh t ht).2]
  have hc : ContinuousOn a (finiteEnd p R) := by
    intro t ht
    apply tendsto_subtype_rng.mpr
    rw [he _ ht]
    exact ((hh t ht).1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (eventually_mem_nhdsWithin.mono fun _ hu => (he _ hu).symm)
  let b := AffineLine.classicalLine P ∘ a
  obtain ⟨I,hI,d,L,hd,hL⟩ := exists_disk_lifts G.cover G.finite hR
    ((AffineLine.classicalLine P).continuous.comp_continuousOn hc)
  let A := powerDisk p (R/2) d
  let F := fun i => N.value ∘ L i
  have he' (z) (hn : z ≠ 0) (hz : ‖z‖ < 1) (y : T) :
      AffineLine.coord (G.f y) = g (A z) ↔ N.point y ∈ range (fun i => L i z) := by
    obtain ⟨hm,_,hcov⟩ := hL z hn hz
    rw [← hcov,mem_preimage,mem_singleton_iff,← he _ hm]
    change AffineLine.coord (G.f y) = AffineLine.coord (AffineLine.of _ _) ↔
      (AffineLine.model P).point (G.f y) = b (A z)
    exact ⟨fun h => congrArg _ (AffineLine.coord_injective h),fun h => congrArg (AffineLine.coord ∘ (AffineLine.model P).value) h⟩
  refine ⟨I,hI,F,A,analytic_powerDisk ..,powerDisk_zero hd,fun i z hz => ?_,fun i z hz => ?_,fun U hU => ?_⟩
  · exact (he' z (by simpa using hz.1) (by simpa using hz.2) _).mpr ⟨i,rfl⟩
  · have hn : z ≠ 0 := by simpa using hz.1
    have hu : ‖z‖ < 1 := by simpa using hz.2
    obtain ⟨hm,hc,_⟩ := hL z hn hu
    apply G.holomorphicCurveAt_of_lift (hc i)
    apply (((hh _ hm).1).comp (analytic_powerDisk ..)).congr
    filter_upwards [eventually_ne_nhds hn,continuousAt_id.norm.eventually_lt continuousAt_const hu] with t ht ht'
    exact ((he' t ht ht' (F i t)).mpr ⟨i,rfl⟩).symm
  filter_upwards [eventually_powerDisk_image (p := p) (half_pos hR) hd hU] with t ht y hy
  obtain ⟨z,hz,hn,hu,rfl⟩ := ht
  obtain ⟨i,hi⟩ := (he' z hn hu y).mp hy
  exact ⟨i,z,hz,congrArg N.value hi⟩

theorem exists_branches {g : ℂ → ℂ} {p : ℂ} (hg : ∀ᶠ t in 𝓝[≠] p, AnalyticAt ℂ g t ∧ g t ∉ P) :
    ∃ (I : Type) (_ : Finite I) (F : I → ℂ → T),
      (∀ i t, t ∈ finiteEnd 0 1 → N.HolomorphicCurveAt (F i) t) ∧
      ∀ U ∈ 𝓝[≠] (0 : ℂ), ∀ᶠ t in 𝓝[≠] p, ∀ y : T, AffineLine.coord (G.f y) = g t →
        ∃ i, ∃ u ∈ U, F i u = y := by
  obtain ⟨I,hI,F,_,_,_,_,ha,h⟩ := G.exists_branches_over hg
  exact ⟨I,hI,F,ha,h⟩

end CurveProjection
end ZilberPink.Coordinates.ProjectiveModel
