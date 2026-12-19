import ZilberPink.YGCompact
import ZilberPink.YGBump
import ZilberPink.YDWeight

/-!
# Weak Laplacians on a planar covering

Test an arbitrary compactly supported locally Lipschitz
function by first reducing to one inverse chart.
-/

namespace ZilberPink.Energy.PlaneAtlas

open Set MeasureTheory Filter Function
open scoped Topology

noncomputable section

variable {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] [T2Space Ω]
  (A : PlaneAtlas Ω) (u : Ω → ℝ) (μ ν : Measure Ω)

def Laplacian : Prop := ∀ i, Weak.Laplacian (A.chart i).domain (u ∘ (A.chart i).lift) (A.localMeasure ν i)

structure Testing (q : Ω → ℝ) : Prop where
  diff : ∀ᵐ x ∂μ, A.DiffAt q x
  test : Integrable q ν
  pair : Integrable (fun x => A.diff q x (A.grad u x)) μ
  parts : (∫ x, q x ∂ν) = -(∫ x, A.diff q x (A.grad u x) ∂μ)

variable {A u μ ν} {q : Ω → ℝ}

theorem Laplacian.locallyFinite (h : A.Laplacian u ν) : IsLocallyFiniteMeasure ν :=
  PlaneAtlas.locallyFinite fun i => (h i).finite

omit [BorelSpace Ω] [T2Space Ω] in
private theorem pair_on {B : Set Ω} (ht : tsupport q ⊆ B) :
    (∫ x in B, A.diff q x (A.grad u x) ∂μ) = ∫ x, A.diff q x (A.grad u x) ∂μ :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hx => by
    rw [(outside (A := A) fun h => hx (ht h)).2,ContinuousLinearMap.zero_apply]

omit [BorelSpace Ω] [T2Space Ω] in
private theorem testing_zero : A.Testing u μ ν 0 := by
  have he (x : Ω) := outside (A := A) (show x ∉ tsupport (0 : Ω → ℝ) by simp)
  refine ⟨.of_forall fun x => (he x).1,integrable_zero _ _ _,?_,?_⟩
  · simp_rw [(he _).2,ContinuousLinearMap.zero_apply]
    exact integrable_zero _ _ _
  · simp [(he _).2]

omit [BorelSpace Ω] [T2Space Ω] in
private theorem Testing.add {f g : Ω → ℝ} (hf : A.Testing u μ ν f) (hg : A.Testing u μ ν g) :
    A.Testing u μ ν (fun x => f x + g x) := by
  have hd := hf.diff.and hg.diff
  have he : (fun x => A.diff (fun y => f y + g y) x (A.grad u x)) =ᵐ[μ]
      fun x => A.diff f x (A.grad u x) + A.diff g x (A.grad u x) := by
    filter_upwards [hd] with x hx
    exact congrArg (fun t : ℂ →L[ℝ] ℝ => t (A.grad u x)) (fderiv_add hx.1 hx.2)
  refine ⟨hd.mono (fun x hx => DifferentiableAt.add hx.1 hx.2),hf.test.add hg.test,(hf.pair.add hg.pair).congr he.symm,?_⟩
  rw [integral_add hf.test hg.test,hf.parts,hg.parts,integral_congr_ae he,integral_add hf.pair hg.pair]
  ring

private theorem testing_chart (ha : A.EuclideanArea μ) (h : A.Laplacian u ν)
    {i : Ω} (hq : A.Regular q) (hc : HasCompactSupport q) (hs : tsupport q ⊆ (A.chart i).region) :
    A.Testing u μ ν q := by
  classical
  let T := A.chart i
  let B := tsupport q
  let K := A.proj '' B
  have hm : MeasurableSet B := (isClosed_tsupport q).measurableSet
  have hk : IsCompact K := hc.image A.cont
  have hu : K ⊆ T.domain := by rintro _ ⟨x,hx,rfl⟩; exact T.project (hs hx)
  let f := T.domain.indicator (q ∘ T.lift)
  have he : EqOn f (q ∘ T.lift) T.domain := fun _ hz => indicator_of_mem hz _
  have hfs : tsupport f ⊆ K := by
    refine closure_minimal ?_ hk.isClosed
    intro z hz
    have hh : z ∈ T.domain := by by_contra ht; exact hz (indicator_of_notMem ht _)
    have hh' : T.lift z ∈ B := subset_closure (fun h' => hz ((he hh).trans h'))
    exact ⟨_,hh',T.proj _ hh⟩
  have hl : LocallyLipschitzOn T.domain f := by
    intro z hz
    obtain ⟨L,S,hS,hL⟩ := hq i hz
    exact ⟨L,S ∩ T.domain,inter_mem hS self_mem_nhdsWithin,fun x hx y hy => by
      rw [he hx.2,he hy.2]
      exact hL hx.1 hy.1⟩
  have hf : IntegrableOn f K (A.localMeasure ν i) :=
    Weak.integrable_local hk hu ((h i).finite K hk hu) hl.continuousOn
  let H := gradient (u ∘ T.lift)
  have hpair : IntegrableOn (fun z => fderiv ℝ f z (H z)) K :=
    Weak.integrable_pair T.open_domain hk hu (h i).measurable ((h i).integrable _ hk hu) hl
  have heq : ∀ x ∈ B, q x = f (A.proj x) := fun x hx =>
    ((he (T.project (hs hx))).trans (congrArg q (T.recover (hs hx)))).symm
  have hd : ∀ x ∈ B, A.diff q x (A.grad u x) = fderiv ℝ f (A.proj x) (H (A.proj x)) := by
    intro x hx
    have hh : f =ᶠ[𝓝 (A.proj x)] q ∘ T.lift := mem_of_superset (T.open_domain.mem_nhds (T.project (hs hx))) he
    rw [diff_eq T (hs hx),grad_eq T (hs hx),hh.fderiv_eq]
  obtain ⟨hqi,hqt⟩ := transfer hm (map_restrict (μ := ν) hm hs) hf heq
  obtain ⟨hpi,hpt⟩ := transfer hm (ha.map_restrict hm hs) hpair hd
  refine ⟨?_,(integrableOn_iff_integrable_of_support_subset (subset_tsupport q)).mp hqi,?_,?_⟩
  · filter_upwards [ae_imp_of_ae_restrict (hq.ae_diff ha hc)] with x hx
    exact by_cases hx (fun hn => (outside hn).1)
  · refine (integrableOn_iff_integrable_of_support_subset ?_).mp hpi
    intro x hx
    by_contra hn
    apply hx
    dsimp only
    rw [(outside (A := A) hn).2,ContinuousLinearMap.zero_apply]
  · have hs' : (∫ x in B, q x ∂ν) = ∫ x, q x ∂ν := setIntegral_eq_integral_of_forall_compl_eq_zero
      fun _ hx => image_eq_zero_of_notMem_tsupport hx
    rw [← hs',← pair_on (show tsupport q ⊆ B from Subset.rfl),hqt,hpt,Weak.test_on hfs,Weak.pair_on hfs]
    exact (h i).parts_local T.open_domain hl (hk.of_isClosed_subset (isClosed_tsupport _) hfs) (hfs.trans hu)

theorem Laplacian.testing (h : A.Laplacian u ν) (ha : A.EuclideanArea μ)
    (hq : A.Regular q) (hc : HasCompactSupport q) : A.Testing u μ ν q :=
  A.compact_test_induction testing_zero (fun _ _ hf hg => hf.add hg)
    (fun _ _ hf hc' hs => testing_chart ha h hf hc' hs) hq hc

omit [BorelSpace Ω] [T2Space Ω] in
theorem Testing.parts_on (h : A.Testing u μ ν q) {B : Set Ω} (hs : tsupport q ⊆ B) :
    (∫ x, q x ∂ν) = ∫ x in B, - A.diff q x (A.grad u x) ∂μ := by
  rw [integral_neg,pair_on hs,h.parts]

end
end ZilberPink.Energy.PlaneAtlas
