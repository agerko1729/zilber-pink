import ZilberPink.GlobalCounts.Immersion
import ZilberPink.GlobalCounts.Chart
import ZilberPink.CompactCounts.Projection
import ZilberPink.CodimensionTestFiber
import ZilberPink.ArcResolutionCone

/-!
# Global subpower counts for variations on smooth bases

Normalize projective coordinates along an ultrafilter of optimal points.
On a punctured polydisk the source parametrization is immersive at the
samples. The local count there gives the global count by a finite cover.
A finite family of algebraic sections assigns distinct optimal points to
optimal subvarieties, preserving their projector denominators.

These bounds prove finiteness at each cutoff. They do not bound the
denominators or establish the general Zilber–Pink conjecture.
-/

namespace ZilberPink.Coordinates.HorizontalDimension
open Set Filter ArcResolution ComplexGerms RankSections RationalAdvance
open scoped Topology
noncomputable section
variable {B : ModelObj} {r k : ℕ}

private theorem normalized_chart {v : Vec B.n} {j : Fin B.n}
    (hv : v ∈ B.M.repCone) (hj : v j = 1) :
    B.M.rep (B.M.vectorPoint v) j ≠ 0 ∧ B.M.chart j (B.M.vectorPoint v) = v := by
  simpa only [hj, div_one] using B.M.vectorPoint_chart hv (hj.trans_ne one_ne_zero)

/-- Normalize by a maximal coordinate before resolving the ultrafilter.
The normalization persists throughout the punctured parameter domain. -/
private theorem immersive_chart (L : Ultrafilter B.X) :
    ∃ (k : ℕ) (j : Fin B.n) (g : Vec k → Vec B.n), AnalyticOnNhd ℂ g (Metric.ball 0 1) ∧
      (∀ u ∈ Metric.ball 0 1, u ∈ torus k → g u ∈ B.M.repCone ∧ g u j = 1) ∧
      ∀ D ∈ 𝓝 (0 : Vec k), ∀ᶠ y in (L : Filter B.X), ∃ u ∈ D, u ∈ Metric.ball 0 1 ∧
        u ∈ torus k ∧ Function.Injective (fderiv ℂ g u) ∧ B.M.vectorPoint (g u) = y := by
  classical
  have hb : ∀ᶠ x in (L : Filter B.X), ∃ j, B.M.rep x j ≠ 0 ∧ ‖B.M.chart j x‖ ≤ 1 := by
    refine Eventually.of_forall fun x => ?_
    obtain ⟨i,hi⟩ := Segre.exists_nonzero (B.M.nonzero x)
    obtain ⟨j,_,hj⟩ := Finset.univ.exists_max_image (fun i => ‖B.M.rep x i‖) ⟨i,Finset.mem_univ _⟩
    have hp := (norm_pos_iff.mpr hi).trans_le (hj _ (Finset.mem_univ _))
    refine ⟨j,norm_pos_iff.mp hp,(pi_norm_le_iff_of_nonneg zero_le_one).mpr fun t => ?_⟩
    rw [ProjectiveModel.chart,norm_div,div_le_one hp]
    exact hj _ (Finset.mem_univ _)
  obtain ⟨j,hj⟩ := Ultrafilter.eventually_exists_iff.mp hb
  let F := L.map (B.M.chart j)
  obtain ⟨z,_,hz⟩ := (isCompact_closedBall (0 : Vec B.n) 1).ultrafilter_le_nhds F
    (le_principal_iff.mpr (hj.mono fun _ h => mem_closedBall_zero_iff.mpr h.2))
  obtain ⟨P⟩ := (inferInstance : Nonempty B.M.ConePresentation)
  let T := {v : Vec B.n | v j = 1}
  have hT : ZerosAt T z := by
    apply (ZerosAt.zero ((analyticAt_pi_iff.mp analyticAt_id j).sub (analyticAt_const (v := (1 : ℂ))))).congr
    exact .of_forall fun _ => sub_eq_zero
  have he : ∀ᶠ v in (F : Filter _), v ∈ P.C ∧ v ∉ P.D ∧ v ∈ T := by
    change ∀ᶠ x in (L : Filter _), B.M.chart j x ∈ P.C ∧ B.M.chart j x ∉ P.D ∧ B.M.chart j x ∈ T
    filter_upwards [hj] with x hx
    have h₁ : B.M.chart j x j = 1 := div_self hx.1
    have hn : B.M.chart j x ≠ 0 := fun h => one_ne_zero (h₁.symm.trans (congrFun h j))
    obtain ⟨hC,hD⟩ := (P.model _ hn).mpr ⟨x,(B.M.rep x j)⁻¹,inv_ne_zero hx.1,funext fun _ => div_eq_inv_mul ..⟩
    exact ⟨hC,hD,h₁⟩
  obtain ⟨k,g,hg,_,_,hq,G,hG,hmap,hi⟩ := immersive_unit hz {P.C,P.D,T} (by
    simp only [Finset.mem_insert,Finset.mem_singleton]
    rintro _ (rfl|rfl|rfl)
    · exact P.algebraicC.zerosAt _
    · exact P.algebraicD.zerosAt _
    exact hT)
  have hv (u : Vec k) (hu : u ∈ Metric.ball 0 1) (ht : u ∈ torus k) :
      g u ∈ B.M.repCone ∧ g u j = 1 := by
    have hc := (hq u hu ht P.C (by simp)).mpr (he.mono fun _ h => h.1)
    have hd : g u ∉ P.D := fun h =>
      (Filter.nonempty_of_mem (inter_mem ((hq u hu ht P.D (by simp)).mp h) he)).elim fun _ h => h.2.2.1 h.1
    have hj : g u j = 1 := (hq u hu ht T (by simp)).mpr (he.mono fun _ h => h.2.2)
    have hn : g u ≠ 0 := fun h => one_ne_zero (hj.symm.trans (congrFun h j))
    exact ⟨.inr ((P.model _ hn).mp ⟨hc,hd⟩),hj⟩
  refine ⟨k,j,g,hg,hv,fun D hD => ?_⟩
  let U := {u ∈ D | u ∈ Metric.ball 0 1 ∧ u ∈ torus k ∧ Function.Injective (fderiv ℂ g u)}
  have hu : U ∈ (G : Filter _) := inter_mem ((hG.trans nhdsWithin_le_nhds) hD)
    (inter_mem ((hG.trans nhdsWithin_le_nhds) (Metric.ball_mem_nhds _ zero_lt_one))
      (inter_mem (hG self_mem_nhdsWithin) hi))
  have hf : g '' U ∈ (F : Filter _) := by
    rw [← hmap]
    change g ⁻¹' (g '' U) ∈ (G : Filter _)
    exact mem_of_superset hu (subset_preimage_image _ _)
  filter_upwards [hj,show ∀ᶠ y in (L : Filter _), B.M.chart j y ∈ g '' U from hf] with y hy hy'
  obtain ⟨u,⟨hD,hu,ht,hi⟩,he⟩ := hy'
  obtain ⟨hc,hn⟩ := hv u hu ht
  obtain ⟨hj,hq⟩ := normalized_chart hc hn
  exact ⟨u,hD,hu,ht,hi,B.M.eq_of_chart_eq hj hy.1 (hq.trans he)⟩

variable (V : Variation B.M r)

/-- Count optimal points by the least denominator of any Lie
witness below the defect of every strictly larger member. -/
theorem subpower_separation (Y : Subvariety B.X) :
    SubpowerCount (optimalPoints V Y) (GradingProjector.separationCost V Y) := by
  apply SubpowerCount.of_ultra
  intro L
  obtain ⟨k,j,g,hg,hv,hl⟩ := immersive_chart (L.map Subtype.val)
  by_cases hk : k = 0
  · subst k
    have he : ∀ᶠ x in (L : Filter (optimalPoints V Y)), x.val = B.M.vectorPoint (g 0) := by
      filter_upwards [hl univ univ_mem] with x hx
      obtain ⟨u,_,_,_,_,hu⟩ := hx
      rw [Subsingleton.elim u 0] at hu
      exact hu.symm
    refine ⟨_,he,fun ε hε => ⟨1,zero_lt_one,?_⟩⟩
    intro H hH S
    have hs : S ⊆ {B.M.vectorPoint (g 0)} := by
      rintro _ ⟨⟨x,hx,rfl⟩,_⟩
      exact hx
    have hn : S.ncard ≤ 1 := by simpa using ncard_le_ncard hs (finite_singleton _)
    have h₁ : (S.ncard : ℝ) ≤ 1 := by exact_mod_cast hn
    exact ⟨(finite_singleton _).subset hs, by simpa using h₁.trans (Real.one_le_rpow hH hε.le)⟩
  let ψ : ManyDisk.Disk k 0 → Vec B.n := g ∘ Prod.fst
  let f := B.M.vectorPoint ∘ ψ
  have hψ : AnalyticAt ℂ ψ 0 := (hg _ (Metric.mem_ball_self zero_lt_one)).comp_of_eq analyticAt_fst rfl
  have hnear (u : Vec k) (hu : u ∈ Metric.ball 0 1) (ht : u ∈ torus k) :
      ∀ᶠ y in 𝓝 u, g y ∈ B.M.repCone ∧ g y j = 1 :=
    ((Metric.isOpen_ball.eventually_mem hu).and (open_torus.eventually_mem ht)).mono fun v h => hv v h.1 h.2
  have hf : ∀ x, x.1 ∈ PuncturedCube.region k → x.2 ∈ Metric.ball 0 1 → B.M.AnalyticSource f x := by
    intro x hx _
    have hu : x.1 ∈ Metric.ball 0 1 := mem_ball_zero_iff.mpr ((pi_norm_lt_iff zero_lt_one).mpr fun i => (hx i).2)
    have ht : x.1 ∈ torus k := fun i => (hx i).1
    have hn : g x.1 ≠ 0 := fun h => one_ne_zero ((hv _ hu ht).2.symm.trans (congrFun h j))
    change B.M.AnalyticSource ((B.M.vectorPoint ∘ g) ∘ Prod.fst) x
    exact ProjectiveModel.AnalyticSource.comp (B.M.vectorPoint_source (hg _ hu)
      ((hnear _ hu ht).mono fun _ h => h.1) hn) analyticAt_fst
  obtain ⟨δ,hδ,hcount⟩ := ManyDisk.subpower_divisor V Y f j ψ (Nat.pos_of_ne_zero hk) hf hψ
  have he : ∀ᶠ x in (L : Filter (optimalPoints V Y)), x.val ∈ ManyDisk.divisorPoints V Y f j ψ δ := by
    filter_upwards [hl _ (Metric.ball_mem_nhds _ hδ)] with x hx
    obtain ⟨u,hδ',hu,ht,hi,he⟩ := hx
    let a : ManyDisk.Disk k 0 := (u,0)
    refine ⟨x.property,a,he,max_le (mem_ball_zero_iff.mp hδ').le (by simpa [a] using hδ.le),ht,?_,?_⟩
    · exact ((continuous_fst.tendsto a).eventually (hnear u hu ht)).mono fun _ h => normalized_chart h.1 h.2
    rw [show fderiv ℂ ψ a = (fderiv ℂ g u).comp (ContinuousLinearMap.fst ℂ _ _) from
      ((hg u hu).differentiableAt.hasFDerivAt.comp a hasFDerivAt_fst).fderiv]
    exact fun _ _ h => Prod.ext (hi h) (Subsingleton.elim _ _)
  exact ⟨_,he,hcount.mono (by rintro _ ⟨x,hx,rfl⟩; exact hx)⟩

/-- Optimal points of bounded Lie denominator satisfy a global subpower
estimate. The input may be defined over arbitrary complex coefficients. -/
theorem subpower_points (Y : Subvariety B.X) :
    SubpowerCount (optimalPoints V Y) (fun y => lieDenominator V (ZilberPink.point y)) := by
  intro ε hε
  obtain ⟨c, hc, h⟩ := subpower_separation V Y ε hε
  refine ⟨c, hc, ?_⟩
  intro H hH S
  obtain ⟨hf, hb⟩ := h H hH
  have hs : S ⊆ {y ∈ optimalPoints V Y | (GradingProjector.separationCost V Y y : ℝ) ≤ H} :=
    fun _ hx => ⟨hx.1, (Nat.cast_le.mpr (GradingProjector.separating_lie hx.1).cost).trans hx.2⟩
  exact ⟨hf.subset hs, (Nat.cast_le.mpr (ncard_le_ncard hs hf)).trans hb⟩

/-- Count all source optima, in every dimension, on a closed input. -/
theorem subpower_optima {D : Set B.X} (hD : IsClosed D) :
    SubpowerCount (optima V.data.e (inside D)) (lieDenominator V) := by
  have hp (Y : Subvariety B.X) :
      SubpowerCount (optima V.data.e (inside (Y : Set B.X))) (lieDenominator V) := by
    obtain ⟨F,hF,_,f,hi,h⟩ := sections_exist V Y
    apply SubpowerCount.of_finite_cover hF (optimalPoints V) (fun x => lieDenominator V (point x))
      (fun T _ => subpower_points V T) (hi.mono (fun _ => relative_of_optimal))
    intro W hw
    obtain ⟨T,hT,h⟩ := h W (relative_of_optimal hw)
    exact ⟨T,hT,h.optimal hw,(denominator_eq_of_same_orbit V (singleton_subset_iff.mpr h.cut.mem_member)
      h.point_rank).le⟩
  letI := B.M.noetherian
  refine SubpowerCount.of_finite_cover (finite_maximalMembers_inside hD)
    (fun Y => optima V.data.e (inside (Y : Set B.X))) (lieDenominator V)
    (fun Y _ => hp Y) Function.injective_id.injOn ?_
  intro W hw
  obtain ⟨Y,hy,hle⟩ := exists_maximal_inside hD hw.1
  exact ⟨Y,hy,⟨hle,fun T ht hl => hw.2 T (Subset.trans ht hy.1) hl⟩,le_rfl⟩

/-- Period defect is orbit dimension minus period dimension.
Its optima form a subset of the source optima. -/
theorem subpower_period_optima {D : Set B.X} (hD : IsClosed D) :
    SubpowerCount (optima V.data.δ (inside D)) (lieDenominator V) :=
  (subpower_optima V hD).mono (CodimensionTest.period_optima_subset V D)

/-- Count the maximal atypical members for the proper period map. -/
theorem subpower_maximal_atypical {z : B.X} {Γ : Subgroup (RationalChange r)} (hg : V.monodromyGroup z ≤ Γ)
    (hl : V.DomainLevel B.smooth z Γ) (hp : IsProperMap (V.hodgePeriodMap hg B.smooth)) :
    SubpowerCount (maximalMembers (BKU.atypical V hg)) (lieDenominator V) := by
  rw [← univ_inter (maximalMembers _)]
  refine subpower_atypical_of_optima V hg hl hp ?_
  intro Y
  rw [univ_inter]
  exact subpower_optima V Y.isClosed

end
end ZilberPink.Coordinates.HorizontalDimension
