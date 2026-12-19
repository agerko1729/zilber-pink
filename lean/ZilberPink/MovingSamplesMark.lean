import ZilberPink.MovingSamplesData
import ZilberPink.PointMotionStrip
import ZilberPink.WallPlotSource

/-!
# Horizontal lifts on moving balls with a prescribed central marking
-/

namespace ZilberPink.Coordinates.Variation

open Filter Precision Separation Tensor MvPolynomial Module
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r)
    {I : Ultrafilter ℕ} {u : ℕ → ℕ} {g κ : ℝ} {Z : ℕ → Subvariety X} {b : ℕ → X} {j : Fin n}

open ProjectiveModel ProjectiveModel.SampleWindow

open Set PathCover Metric WeightEstimate

theorem exists_marked_ball (hs : M.Smooth) {d : ℕ} {c : Vec d} {R : ℝ} (hR : 0 < R)
    {f : Vec d → X} (hf : ∀ z ∈ ball c R, M.AnalyticSource f z)
    {x y : X} (γ : Path (M.point y) (M.point x)) (hy : f c = y) :
    ∃ H : Vec d → Mat r, H c = (V.transportedFrame γ).val ∧
      ∀ z ∈ ball c R, MarkedSource V.weight V.label (V.Q x) H z ∧
        ∃ δ : Path (M.point (f z)) (M.point x), (V.transportedFrame δ).val = H z := by
  classical
  subst y
  let U := ball c R
  have h₀ : c ∈ U := mem_ball_self hR
  let b : U := ⟨c,h₀⟩
  let q : Total (M.point x) := ⟨M.point (f c),.mk γ.symm⟩
  letI : ContractibleSpace U := (convex_ball _ _).contractibleSpace ⟨c,h₀⟩
  letI : LocPathConnectedSpace U := isOpen_ball.locPathConnectedSpace
  have hc : ContinuousOn (M.point ∘ f) U := fun z hz =>
    (ProjectiveModel.AnalyticSource.continuousAt (hf z hz)).continuousWithinAt
  let F : C(U,M.Points) := ⟨U.restrict (M.point ∘ f),continuousOn_iff_continuous_restrict.mp hc⟩
  obtain ⟨G,⟨hG,he⟩,_⟩ := (TraceBound.base_covering hs _).existsUnique_continuousMap_lifts F b q rfl
  let L := fun z => if hz : z ∈ U then G ⟨z,hz⟩ else q
  have hl (z : Vec d) (hz : z ∈ U) : L z = G ⟨z,hz⟩ := dif_pos hz
  have hL : ContinuousOn L U := by
    rw [continuousOn_iff_continuous_restrict,show U.restrict L = G from funext fun z => hl z z.2]
    exact G.continuous
  let A := fun z => V.backChange (L z)
  have hA : A c = V.transportChange γ := by
    change V.backChange (L c) = _
    rw [show L c = q from (hl c h₀).trans hG,backChange]
    change (V.arcChange (Homeomorph.refl M.Points) (.mk γ.symm))⁻¹ = _
    rw [arcChange_mk]
    change (V.transportChange γ.symm)⁻¹ = _
    rw [transportChange_symm,inv_inv]
  let H := fun z => (A z).l * V.H (f z) (f z)
  refine ⟨H,by unfold H; rw [hA]; rfl,fun z hz => ?_⟩
  have hproj (z) (hz : z ∈ U) : (L z).proj = M.point (f z) := (congrArg Total.proj (hl z hz)).trans (congrFun he _)
  have hw : ∃ δ : Path (M.point (f z)) (M.point x), V.transportChange δ = A z := by
    rw [← hproj z hz]
    exact V.backChange_reached (L z)
  obtain ⟨δ,hδ⟩ := hw
  have he : (V.transportedFrame δ).val = H z := congrArg (fun e : RationalChange r => e.l * V.H (f z) (f z)) hδ
  have ht : ∀ᶠ t in 𝓝 z, ∃ h : f t ∈ V.patch (f z), A t = A z * V.transition h (V.covers (f t)) := by
    filter_upwards [(hL.continuousAt (isOpen_ball.mem_nhds hz)).eventually (V.backChange_near (L z)),
      isOpen_ball.eventually_mem hz] with t ht hh
    simpa only [hproj t hh,hproj z hz,M.value_point] using ht
  refine ⟨⟨he ▸ V.polarized_transportedFrame δ,?_⟩,δ,he⟩
  intro m p hp h₀
  have hplot : M.Plot (fun s => (f ∘ p) (0+s)) := by simpa only [zero_add] using hf z hz p hp h₀
  have ht' : Tendsto p (𝓝 0) (𝓝 z) := h₀ ▸ hp.continuousAt.tendsto
  subst z
  have hh := V.markedAt_of_local_transport (A ∘ p) (f := f ∘ p) (t := 0) hplot δ hδ (ht'.eventually ht)
  simpa only [Function.comp_def,zero_add,H] using hh.2

end
end ZilberPink.Coordinates.Variation
