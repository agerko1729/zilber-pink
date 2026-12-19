import ZilberPink.LiftBranchBound
import ZilberPink.PlotLift
import ZilberPink.AdherenceChart

/-!
# Dense maximal period rank on a holomorphic parametrization with interior image

A local section on some open part of the image attains full
rank. Analytic equations for rank deficiency continue along
the parameter domain.
-/

namespace ZilberPink.Coordinates.DomainQuotient.BranchMap

open ComplexGerms.LocalBranch Set Filter Function Module
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n d r k p : ℕ} {M : ProjectiveModel X n}
    {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {Γ : Subgroup (RationalChange r)} {D : Set (polarizedFrames w a Q)}
    (P : BranchMap M Γ D p) {f : Vec d → X} {t : Vec d} {U : Set (Vec d)}

variable (hs : M.Smooth) (ho : IsOpen U) (hc : IsPreconnected U) (hf : ∀ t ∈ U, M.AnalyticSource f t)
    (h : (interior ((M.point ∘ f) '' U)).Nonempty)

include hs ho hf h in
private theorem not_all_small : ¬ ∀ t ∈ U, BranchSmall p (P.val ∘ f) t := by
  intro hl
  obtain ⟨b,hb⟩ := h
  let x := M.value b
  obtain ⟨A⟩ := hs.2.exists_local_plot x
  obtain ⟨_,⟨L⟩⟩ := P.charts (P.val x)
  let W := U ∩ (P.val ∘ f) ⁻¹' L.region
  have hw : IsOpen W := isOpen_iff_mem_nhds.mpr fun y hy =>
    inter_mem (ho.mem_nhds hy.1) ((P.branchAnalytic (hf y hy.1)).1 (L.isOpen.mem_nhds hy.2))
  let G := P.coord L ∘ f
  have hg : AnalyticOnNhd ℂ G W := fun _ ht => (P.branchAnalytic (hf _ ht.1)).2 L ht.2
  let F := P.coord L ∘ A.g
  have hF : M.GermAnalytic (P.coord L) (A.g 0) := by rw [A.center]; exact P.germ L L.mem
  have ha : AnalyticAt ℂ F 0 := hF.plot A.plot
  have he : ∀ᶠ t in 𝓝 0, F t ∈ G '' W := by
    have h₀ : (M.point ∘ A.g) 0 = b := congrArg M.point A.center
    have ht : Tendsto (M.point ∘ A.g) (𝓝 0) (𝓝 b) := by
      simpa only [h₀] using A.plot.continuousAt_point.tendsto
    filter_upwards [ht.eventually (mem_interior_iff_mem_nhds.mp hb),
      ht.eventually ((P.continuous.tendsto b).eventually (L.isOpen.mem_nhds L.mem))] with t ht ht'
    obtain ⟨y,hy,he⟩ := ht
    have he' : f y = A.g t := congrArg M.value he
    exact ⟨y,⟨hy,by change P.val (f y) ∈ L.region; rwa [he']⟩,congrArg (P.coord L) he'⟩
  have hd : Full p F 0 := P.full L L.mem A
  obtain ⟨t,ht,ha,he⟩ := (hd.and_eventually (ha.eventually_analyticAt.and (eventually_eventually_nhds.mpr he))).exists
  have h₁ := eventually_rank_ge ha (show p ≤ derivativeRank F t from ht.ge)
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp (ha.eventually_analyticAt.and (h₁.and he))
  obtain ⟨s,hs,_,q,hq,hu⟩ := lift_in_sections (d := fun _ : Unit => d) (F := fun _ => G) (U := fun _ => W)
    (fun _ => analytic_sectionCover hw hg) Metric.isOpen_ball ⟨t,Metric.mem_ball_self hε⟩
    (fun u hu => (hb hu).1) (fun _ hu => mem_iUnion.mpr ⟨(),(hb hu).2.2⟩)
  have hq' := hu.self_of_nhds.1
  have hre : G ∘ q =ᶠ[𝓝 s] F := hu.mono fun _ h => h.2
  have hle : derivativeRank F s ≤ derivativeRank G (q s) := by
    have he : derivativeRank F s = derivativeRank (G ∘ q) s := by unfold derivativeRank;rw [hre.fderiv_eq]
    exact he.le.trans (rank_comp_le hq (hg _ hq')).1
  exact (not_lt_of_ge (hb hs).2.1) (hle.trans_lt (hl _ hq'.1 L hq'.2))

include hs ho hc hf h in
theorem branchFull_of_interior (ht : t ∈ U) : BranchFull p (P.val ∘ f) t := by
  intro u k L hL
  let S := {v | BranchSmall p (P.val ∘ f) v}
  have ha : ∀ v ∈ U, ComplexGerms.ZerosAt S v := by
    intro v hv
    obtain ⟨_,⟨T⟩⟩ := P.charts (P.val (f v))
    exact zerosAt_branchSmall T T.mem ((ho.eventually_mem hv).mono fun y hy => P.branchAnalytic (hf y hy))
  intro hn
  apply P.not_all_small hs ho hf h
  have he : S ∈ 𝓝 t := by
    filter_upwards [ho.mem_nhds ht,(P.branchAnalytic (hf t ht)).1.eventually (L.isOpen.mem_nhds hL),hn] with v hv hx hn
    exact (branchSmall_iff L hx (P.branchAnalytic (hf v hv))).mpr
      (lt_of_le_of_ne (P.rank_le_of_source hs (hf v hv) L hx) hn)
  exact (ComplexGerms.AttachedChart.propagate hc ha ht he).trans interior_subset

end ZilberPink.Coordinates.DomainQuotient.BranchMap
