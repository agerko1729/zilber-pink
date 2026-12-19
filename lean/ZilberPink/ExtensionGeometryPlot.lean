import ZilberPink.ExtensionGeometryLimit
import ZilberPink.GOOpenPaths

/-!
# Limits in coordinates on a smooth compactification
-/

namespace ZilberPink.Coordinates.HorizontalExtension

open PuncturedLine Filter Set ComplexGerms ProjectiveModel
open scoped Topology Matrix.Norms.Elementwise

variable {X : Type} [TopologicalSpace X] {n r d k : ℕ} {M : ProjectiveModel X n}
    {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {H : X → Mat r} {x : X} {U W : Set X}

def PlotHodgeAt (M : ProjectiveModel X n) (w : ℤ) (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ)
    (H : X → Mat r) (x : X) : Prop :=
  Polarized w a Q (H x) ∧ ∀ d (f : Vec d → X), M.Plot f → f 0 = x → ∃ F, HorizontalFrame a (H ∘ f) F

theorem PlotHodgeAt.shift {f : Vec d → X} {t : Vec d} (h : PlotHodgeAt M w a Q H (f t))
    (hf : M.Plot (fun v => f (t+v))) : MarkedAt w a Q (H ∘ f) t :=
  ⟨h.1,h.2 _ _ hf (congrArg f (add_zero t))⟩

theorem plotHodgeAt_of_local (P : M.LocalPlot univ x d) (h : Polarized w a Q (H x))
    {F : Vec d → Mat r} (hF : HorizontalFrame a (H ∘ P.g) F) : PlotHodgeAt M w a Q H x := by
  refine ⟨h,fun k f hf he => ?_⟩
  subst x
  obtain ⟨_,ha,hf'⟩ := P.factor hf (.of_forall fun _ => mem_univ _)
  let q := P.q ∘ M.chart P.j ∘ f
  have hq : AnalyticAt ℂ q 0 := P.analytic.comp_of_eq ha rfl
  have h₀ : q 0 = 0 := P.origin
  have ht : Tendsto q (𝓝 0) (𝓝 0) := by simpa only [h₀] using hq.continuousAt.tendsto
  refine ⟨F ∘ q,fun i j => (hF.analytic i j).comp_of_eq hq h₀,?_,fun v j => ?_⟩
  · filter_upwards [ht.eventually hF.flags,hf'] with t ht he
    exact ⟨ht.1,fun p => (ht.2 p).trans (congrArg (fun z => step a (H z) p) he.symm)⟩
  have hd : tangent (F ∘ q) v = tangent F (fderiv ℂ q 0 v) := by
    ext u l
    change fderiv ℂ ((fun t => F t u l) ∘ q) 0 v = _
    have h : DifferentiableAt ℂ (fun t => F t u l) (q 0) := h₀.symm ▸ (hF.analytic u l).differentiableAt
    rw [fderiv_comp 0 h hq.differentiableAt,ContinuousLinearMap.comp_apply,h₀]
    rfl
  rw [hd,Function.comp_apply,h₀]
  exact hF.horizontal _ j

variable [IrreducibleSpace X]

theorem generic_plot (P : M.LocalPlot univ x d) (ho : IsOpen U) (hn : U.Nonempty) :
    ∀ᶠ t in generic (0 : Vec d), P.g t ∈ U := by
  obtain ⟨B,hB,hc,h₀,E,he,hF⟩ := M.plot_equations (x := 0) (f := P.g)
    (by simpa only [zero_add] using P.plot) ho.isClosed_compl
  have hs : M.Near x (· ∈ P.g '' B) := P.near_of_eventually ((hB.eventually_mem h₀).mono fun _ h => mem_image_of_mem _ h)
  obtain ⟨_,hy,b,hb,rfl⟩ := M.exists_in_open_near ho hn hs
  have h : ¬ ∀ f ∈ E, f b = 0 := fun hh => (hF b hb).mpr hh hy
  push Not at h
  obtain ⟨f,hf,hv⟩ := h
  refine ⟨f,he f hf _ h₀,?_,(hB.eventually_mem h₀).mono fun t ht he => ?_⟩
  · by_contra! heq
    exact hv ((he f hf).eqOn_zero_of_preconnected_of_eventuallyEq_zero hc h₀ heq hb)
  exact not_not.mp fun hu => he ((hF _ ht).mp hu f hf)

theorem exists_plot_limit (P : M.LocalPlot univ x d) (ho : IsOpen U) (hn : U.Nonempty)
    (h : M.Near x (fun y => y ∈ U → PlotHodgeAt M w a Q H y)) :
    ∃ B, Polarized w a Q B ∧
      Tendsto (fun y => parts a (H (M.value y))) (𝓝[M.value ⁻¹' U] (M.point x)) (𝓝 (parts a B)) := by
  have hm : ∀ᶠ t in 𝓝 (0 : Vec d), P.g t ∈ U → MarkedAt w a Q (H ∘ P.g) t := by
    filter_upwards [P.plot.eventually_plot,P.plot.eventually_of_near (P.center.symm ▸ h)] with t ht hh hu
    exact (hh hu).shift ht
  obtain ⟨B,hB,ht⟩ := exists_limit ((generic_plot P ho hn).mp (hm.filter_mono generic_le_nhds))
  refine ⟨B,hB,fun S hS => eventually_nhdsWithin_iff.mpr ((M.eventually_point_iff x _).mpr ?_)⟩
  obtain ⟨D,hD,hcl,hsub⟩ := exists_mem_nhds_isClosed_subset hS
  apply P.near_of_eventually
  filter_upwards [eventually_generic_near (ht.eventually hD),hm.eventually_nhds,P.plot.eventually_plot] with t ht hh hp hu
  have he : ∀ᶠ y in 𝓝 t, P.g y ∈ U := by
    simpa only [mem_compl_iff,not_not] using M.avoid_near hp ho.isClosed_compl (not_not.mpr hu)
  exact hsub (hcl.mem_of_tendsto ((continuousAt_parts (he.mp hh)).tendsto.mono_left generic_le_nhds) ht)

end ZilberPink.Coordinates.HorizontalExtension
