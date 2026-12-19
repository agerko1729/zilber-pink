import ZilberPink.UFFiberDimension
import ZilberPink.MTPullbackRanks

/-!
# Dimension of the closure of a regular image

A generic local section lifts an immersion of the image closure.
An injective regular map preserves dimension by the fiber estimate.
-/

namespace ZilberPink.Coordinates.ProjectiveModel.RegularInCharts

open Set Filter Module
open scoped Topology

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T] {n m : ℕ}
    {M : ProjectiveModel X n} {N : ProjectiveModel T m} {f : X → T}
    (hf : M.RegularInCharts N f) (Y : Subvariety X)

theorem sdim_imageClosure_le : sdim (hf.imageClosure Y) ≤ sdim Y := by
  let Z := hf.imageClosure Y
  obtain ⟨x, hx, hn⟩ := hf.exists_near_plot_lifts Y
  obtain ⟨E, hE, hne, hreg⟩ := N.generic_immersedPlot_on Z
  have hcl : N.point x ∈ closure (N.value ⁻¹' ((Z : Set T) \ E)) := by rwa [N.closure_diff hE hne]
  have hv {P : T → Prop} (h : N.Near x P) : ∀ᶠ z in 𝓝 (N.point x), P (N.value z) :=
    (N.eventually_point_iff x (fun z => P (N.value z))).mpr h
  obtain ⟨u, ⟨hu, hue⟩, hl⟩ := ((mem_closure_iff_frequently.mp hcl).and_eventually (hv hn)).exists
  obtain ⟨A⟩ := hreg (N.value u) hu hue
  obtain ⟨g, hg, hY, he⟩ := hl _ A.g A.center A.plot A.lands
  obtain ⟨i, j, L, hi, hL, hF⟩ := hf.holomorphicInCharts (g 0)
  have h₀ : f (g 0) = N.value u := he.eq_of_nhds.trans A.center
  have hj : N.rep (N.value u) j ≠ 0 := h₀ ▸ hF.self.1
  let F := M.chart i ∘ g
  have heq : L ∘ F =ᶠ[𝓝 0] N.chart j ∘ A.g := by
    filter_upwards [hg.eventually_of_near hF, he] with t ht he
    exact ht.2.symm.trans (congrArg (N.chart j) he)
  have hinj : Function.Injective (fderiv ℂ F 0).toLinearMap := by
    intro a b hab
    apply A.injective_chart hj
    rw [← heq.fderiv_eq, fderiv_comp 0 (show DifferentiableAt ℂ L (F 0) from hL.differentiableAt)
      (hg.analytic_chart hi).differentiableAt]
    exact congrArg (fderiv ℂ L (F 0)) hab
  have hr := M.plot_rank_le_sdim Y hg hi hY
  change (finrank ℂ (fderiv ℂ F 0).toLinearMap.range : ℤ) ≤ sdim Y at hr
  rw [LinearMap.finrank_range_of_inj hinj, finrank_pi, Fintype.card_fin] at hr
  exact hr

theorem sdim_imageClosure_eq_of_injOn (hi : InjOn f (Y : Set X)) :
    sdim (hf.imageClosure Y) = sdim Y := by
  letI := M.t1
  obtain ⟨x, hx⟩ := Y.isIrreducible.nonempty
  let Z : Subvariety X := ⟨{x}, isIrreducible_singleton, isClosed_singleton⟩
  have hZ : Z ∈ maximalMembers (inside (fiberIn f Y (f x))) := by
    refine ⟨singleton_subset_iff.mpr ⟨hx, rfl⟩, fun A hA => not_lt_of_ge ?_⟩
    exact fun y hy => hi (hA hy).1 hx (hA hy).2
  have hm : IsMin Z := by
    intro A hA
    obtain ⟨y, hy⟩ := A.isIrreducible.nonempty
    exact singleton_subset_iff.mpr ((show y = x from hA hy) ▸ hy)
  have hd : sdim Z = 0 := by rw [sdim, Order.height_eq_zero.mpr hm]; rfl
  have h := hf.fiber_dim hZ
  exact le_antisymm (hf.sdim_imageClosure_le Y) (by omega)

end ZilberPink.Coordinates.ProjectiveModel.RegularInCharts
