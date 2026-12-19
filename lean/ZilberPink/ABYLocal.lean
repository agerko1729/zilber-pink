import ZilberPink.UFImageDimension

/-!
# Comparing dimensions at a submersive point

Factor the small source plot and a lift of a full
target plot through the same larger source plot.
Rank-nullity bounds the loss of dimension.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Filter Set Module
open scoped Topology

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T] {n m d k : ℕ}
    {M : ProjectiveModel X n} {N : ProjectiveModel T m} {f : X → T}
    {Y Z : Subvariety X} {x : X}

private theorem factor_plot (A : M.LocalPlot (Y : Set X) x d) {b : Vec k → X}
    (hb : b 0 = x) (hp : M.Plot b) (hy : ∀ᶠ t in 𝓝 0, b t ∈ (Y : Set X)) :
    ∃ g : Vec k → Vec d, g 0 = 0 ∧ AnalyticAt ℂ g 0 ∧ b =ᶠ[𝓝 0] A.g ∘ g := by
  subst x
  obtain ⟨_,ha,he⟩ := A.factor hp hy
  exact ⟨A.q ∘ M.chart A.j ∘ b,A.origin,A.analytic.comp_of_eq ha rfl,he⟩

private theorem derivative_eq {a : Vec k → Vec m} {b : Vec d → Vec m} {g : Vec k → Vec d}
    (hg : g 0 = 0) (hb : AnalyticAt ℂ b 0) (ha : AnalyticAt ℂ g 0) (he : a =ᶠ[𝓝 0] b ∘ g) :
    (fderiv ℂ a 0).toLinearMap = (fderiv ℂ b 0).toLinearMap.comp (fderiv ℂ g 0).toLinearMap := by
  rw [he.fderiv_eq,fderiv_comp 0 (hg.symm ▸ hb.differentiableAt) ha.differentiableAt,hg]
  rfl

private theorem kernel_rank_le (A : Vec d →ₗ[ℂ] Vec m) (B : Vec k →ₗ[ℂ] Vec d)
    (hi : Function.Injective B) : finrank ℂ (A.comp B).ker ≤ finrank ℂ A.ker := by
  let L := (B.domRestrict (A.comp B).ker).codRestrict A.ker (fun v => v.property)
  exact LinearMap.finrank_le_finrank_of_injective (f := L)
    (fun _ _ he => Subtype.ext (hi (congrArg Subtype.val he)))

theorem RegularInCharts.relative_dim_le_at (hf : M.RegularInCharts N f) (hZY : Z ≤ Y)
    (A : M.ImmersedPlot Y x (Order.height Y).toNat) (B : M.ImmersedPlot Z x (Order.height Z).toNat)
    (C : N.ImmersedPlot (hf.imageClosure Y) (f x) (Order.height (hf.imageClosure Y)).toNat)
    {v : Vec (Order.height (hf.imageClosure Y)).toNat → X} (hv : v 0 = x) (hp : M.Plot v)
    (hy : ∀ᶠ t in 𝓝 0, v t ∈ (Y : Set X)) (he : f ∘ v =ᶠ[𝓝 0] C.g) :
    sdim Z - sdim (hf.imageClosure Z) ≤ sdim Y - sdim (hf.imageClosure Y) := by
  obtain ⟨g,hg,hga,hge⟩ := factor_plot A.toLocalPlot B.center B.plot (B.lands.mono fun _ ht => hZY ht)
  obtain ⟨u,hu,hua,hue⟩ := factor_plot A.toLocalPlot hv hp hy
  have hj := A.chart.self_of_nhds
  have hi := C.chart.self_of_nhds
  rw [A.center] at hj
  rw [C.center] at hi
  let F := N.chart C.j ∘ f ∘ A.g
  have ha : AnalyticAt ℂ F 0 :=
    (hf.preservesPlots A.plot).analytic_chart (by simpa only [Function.comp_apply,A.center] using hi)
  let L := (fderiv ℂ F 0).toLinearMap
  let P := (fderiv ℂ g 0).toLinearMap
  have hP : Function.Injective P := by
    have he := derivative_eq hg (A.plot.analytic_chart A.chart.self_of_nhds) hga (hge.fun_comp (M.chart A.j))
    intro s t hst
    apply B.injective_chart hj
    change (fderiv ℂ (M.chart A.j ∘ B.g) 0).toLinearMap s = (fderiv ℂ (M.chart A.j ∘ B.g) 0).toLinearMap t
    rw [he]
    exact congrArg (fderiv ℂ (M.chart A.j ∘ A.g) 0) hst
  have hr : sdim (hf.imageClosure Y) ≤ (finrank ℂ L.range : ℤ) := by
    have h := derivative_eq hu ha hua ((he.symm.fun_comp (N.chart C.j)).trans (hue.fun_comp (N.chart C.j ∘ f)))
    have hle : (fderiv ℂ (N.chart C.j ∘ C.g) 0).toLinearMap.range ≤ L.range := by
      rw [h]
      exact LinearMap.range_comp_le_range _ _
    have hh := Submodule.finrank_mono hle
    rw [LinearMap.finrank_range_of_inj (f := (fderiv ℂ (N.chart C.j ∘ C.g) 0).toLinearMap) C.immersed,
      finrank_pi,Fintype.card_fin] at hh
    exact Int.ofNat_le.mpr hh
  have hs : (finrank ℂ (L.comp P).range : ℤ) ≤ sdim (hf.imageClosure Z) := by
    have hh : (fderiv ℂ (N.chart C.j ∘ f ∘ B.g) 0).toLinearMap = L.comp P :=
      derivative_eq hg ha hga (hge.fun_comp (N.chart C.j ∘ f))
    rw [← hh]
    exact N.plot_rank_le_sdim _ (hf.preservesPlots B.plot) (by simpa only [Function.comp_apply,B.center] using hi)
      (B.lands.mono fun _ h => subset_closure ⟨_,h,rfl⟩)
  have h₁ := L.finrank_range_add_finrank_ker
  have h₂ := (L.comp P).finrank_range_add_finrank_ker
  rw [finrank_pi,Fintype.card_fin] at h₁ h₂
  have hk := kernel_rank_le L P hP
  unfold sdim at *
  omega

end ZilberPink.Coordinates.ProjectiveModel
