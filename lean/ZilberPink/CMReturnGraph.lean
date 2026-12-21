import ZilberPink.PeriodExcessRows
import ZilberPink.CMGenericSection
import ZilberPink.BKUReturnLocal
import ZilberPink.BKUHeckeClosed
import ZilberPink.SPProductPlot
import ZilberPink.SingularLocus
import ZilberPink.UFSubvarietyModel

/-!
# Rational correspondences near a full immersive period chart
-/

namespace ZilberPink.Coordinates.Variation

open Function Set Filter
open scoped Topology
noncomputable section

open ComplexGerms
open scoped Matrix.Norms.Elementwise

variable {B : ModelObj} {r d : ℕ} (V : Variation B.M r) {x : B.X}
    (L : B.M.ImmersedPlot (whole B.X) x d) {F : Vec d → Mat r}
    (hF : HorizontalFrame V.label (V.H x ∘ L.g) F) (hk : flagRank V.label F = d)
    (ha : V.data.a (whole B.X) = d) (e : RationalChange r)
    (he : e.l ∈ V.genericGroup x)
    (hfix : ∀ p, step V.label (e.l * V.H x x) p = step V.label (V.H x x) p)

include hF hk ha he hfix in
private theorem return_chart :
    ∃ h : Vec d → Vec d, AnalyticAt ℂ h 0 ∧ h 0 = 0 ∧ Injective (fderiv ℂ h 0) ∧
      ∀ᶠ t in 𝓝 0, ReturnLocus.Match V x e ⟨L.g t,L.g (h t)⟩ := by
  have hs := B.smooth
  let G := V.genericGroup x
  let O := orbitFrames V.label (realIdentityGroup G) (V.H x x)
  have hG := V.rational_genericGroup hs x
  have hT := V.torus_subset_genericGroup x
  have hB := V.polarized x x (V.covers x)
  have hM : MapsTo e.act G G := by
    intro A hA
    have ht := hG.inv_mem he
    rw [Matrix.inv_eq_right_inv e.lv] at ht
    exact hG.mul_mem _ (hG.mul_mem _ he _ hA) _ ht
  have hf : AnalyticAt ℂ F 0 := analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr (hF.analytic i)
  have hh := (V.exists_genericGroup_near hs (V.openPatch x x (V.covers x))).1
  unfold GroupGerm at hh
  have hO : B.M.Near x fun y => V.H x y ∈ O :=
    (hh.and (V.near_real_orbit_of_subset hs (V.covers x) hG (pointGroup_le _ _ _ hG hT))).mono
      fun y h => h.2 (h.1 (mem_univ y)).2
  have h₁ : ∀ᶠ t in 𝓝 0, F t ∈ O := by
    filter_upwards [hF.flags,L.plot.eventually_of_near (L.center.symm ▸ hO)] with t h k
    rw [L.center] at k
    exact mem_orbitFrames_of_step_eq h.1 h.2 k
  have hr : RegularAt (flagSlice V.label O (F 0)) 1 d := by
    have hd := hG.regularAt_realOrbit_of_mem hB hT h₁.self_of_nhds
    have hR := domain_eq_generic_rank (B:=B) V x
    rw [←hR,ha] at hd
    exact hd
  have he₀ : ∀ p, step V.label (e.l * F 0) p = step V.label (F 0) p := by
    have h : ∀ p, step V.label (F 0) p = step V.label (V.H x x) p := by
      simpa only [Function.comp_apply,L.center] using hF.flags.self_of_nhds.2
    exact fun p => (step_mul_congr e.l (h p)).trans ((hfix p).trans (h p).symm)
  obtain ⟨h,hh,h₀,hi,hm⟩ := e.exists_analytic_return hG hM hB.basis hr hf h₁ hk.ge he₀
  refine ⟨h,hh,h₀,hi,?_⟩
  have ht : Tendsto h (𝓝 0) (𝓝 0) := by simpa only [h₀] using hh.continuousAt.tendsto
  filter_upwards [hm,hF.flags,ht.eventually hF.flags] with t ht' hu hv p
  exact (step_mul_congr e.l (hu.2 p).symm).trans ((ht' p).trans (hv.2 p))

private theorem whole_of_immersed {g : Vec d → B.X} (hg : B.M.Plot g) {j : Fin B.n}
    (hj : B.M.rep (g 0) j ≠ 0) (hi : Injective (fderiv ℂ (B.M.chart j ∘ g) 0))
    (hd : sdim (whole B.X) = (d : ℤ)) (Y : Subvariety B.X)
    (hl : ∀ᶠ t in 𝓝 0, g t ∈ (Y : Set B.X)) : Y = whole B.X := by
  have hm := B.M.plot_rank_le_sdim Y hg hj hl
  rw [LinearMap.finrank_range_of_inj hi,Module.finrank_pi,Fintype.card_fin] at hm
  by_contra hn
  have hh := sdim_strictMono B.smooth.1 (lt_of_le_of_ne (le_whole Y) hn)
  omega

open ProjectiveModel Segre

include hF hk ha he hfix in
/-- Locally the rational action is a biholomorphism between period
charts. Every algebraic subvariety containing its graph germ has
dominant projections to both factors. -/
theorem exists_return_graph :
    ∃ (g : Vec d → (B.product B).X) (i : Fin (B.product B).n),
      g 0 = ⟨x,x⟩ ∧ (B.product B).M.Plot g ∧ (B.product B).M.rep (g 0) i ≠ 0 ∧
      Injective (fderiv ℂ ((B.product B).M.chart i ∘ g) 0) ∧
      (∀ᶠ t in 𝓝 0, ReturnLocus.Match V x e (g t)) ∧
      ∀ Y : Subvariety (B.product B).X, (∀ᶠ t in 𝓝 0, g t ∈ (Y : Set (B.product B).X)) →
        (B.M.regular_fst B.M).imageClosure Y = whole B.X ∧
        (B.M.regular_snd B.M).imageClosure Y = whole B.X := by
  obtain ⟨h,hh,h₀,hi,hm⟩ := V.return_chart L hF hk ha e he hfix
  let M := B.M
  let g : Vec d → M.Product M := fun t => ⟨L.g t,L.g (h t)⟩
  let i := index L.j L.j
  let T := M.chart L.j ∘ L.g
  let U := (M.segre M).chart i ∘ g
  have ht : Tendsto h (𝓝 0) (𝓝 0) := by simpa only [h₀] using hh.continuousAt.tendsto
  have hr := ht.eventually L.chart
  have hc : ∀ᶠ t in 𝓝 0, (M.segre M).rep (g t) i ≠ 0 :=
    (L.chart.and hr).mono fun _ h' => (M.segre_nonzero_iff M).mpr h'
  have hT : AnalyticAt ℂ T 0 := L.plot.analytic_chart L.chart.self_of_nhds
  have hR := hT.comp_of_eq hh h₀
  have hU : AnalyticAt ℂ U 0 :=
    (analyticAt_tensor hT hR).congr (.of_forall fun t => (M.segre_chart M (g t) L.j L.j).symm)
  have hg : g 0 = ⟨x,x⟩ := by simp only [g,h₀,L.center]
  have hu : Injective (fderiv ℂ U 0) := by
    let C := PeriodExcess.select (fun j : Fin B.n => index j L.j)
    have heq : C ∘ U =ᶠ[𝓝 0] T := hr.mono fun t ht' => M.segre_chart_col M (i:=L.j) (j:=L.j) (u:=g t) ht'
    have hd := heq.fderiv_eq (𝕜:=ℂ)
    rw [fderiv_comp _ C.differentiableAt hU.differentiableAt,C.fderiv] at hd
    have ht' : Injective (fderiv ℂ T 0) := L.immersed
    rw [←hd] at ht'
    exact fun a b hab => ht' (congrArg C hab)
  refine ⟨g,i,hg,⟨i,hc,hU⟩,hc.self_of_nhds,hu,hm,fun Y hl => ?_⟩
  have hd : sdim (whole B.X) = (d : ℤ) := congrArg (fun k : ℕ => (k : ℤ)) (M.immersedPlot_dimension L).symm
  constructor
  · apply whole_of_immersed L.plot L.chart.self_of_nhds L.immersed hd
    exact hl.mono fun _ hu => subset_closure ⟨_,hu,rfl⟩
  have heq : Injective (fderiv ℂ (T ∘ h) 0) := by
    have hT' : DifferentiableAt ℂ T (h 0) := by rw [h₀];exact hT.differentiableAt
    rw [fderiv_comp _ hT' hh.differentiableAt,h₀]
    exact L.immersed.comp hi
  apply whole_of_immersed (g:=L.g ∘ h) ⟨L.j,hr,hR⟩ hr.self_of_nhds heq hd
  exact hl.mono fun _ hu => subset_closure ⟨_,hu,rfl⟩

end
end ZilberPink.Coordinates.Variation
