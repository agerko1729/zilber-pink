import ZilberPink.BoundaryFamilyRegion
import Mathlib.Analysis.Complex.Convex

/-! A uniform punctured disk for comparisons over a moving end. -/

namespace ZilberPink.Fuchsian.BoundaryFamily

open Matrix Filter Set Metric Infinitesimal Coordinates DiskFlow
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {s : E} {Γ : Subgroup (RationalChange r)}

private theorem connected_disk {R : ℝ} (hp : 0 < R) : IsPathConnected (ball (0:ℂ) R \ {0}) := by
  have he : ball (0:ℂ) R \ {0} = Complex.exp '' {w : ℂ | w.re < Real.log R} := by
    ext t
    constructor
    · intro h
      have hn : t ≠ 0 := h.2
      have hh : ‖t‖ < R := by simpa using h.1
      refine ⟨Complex.log t,?_,Complex.exp_log hn⟩
      simpa only [mem_setOf_eq,Complex.log_re] using Real.log_lt_log (norm_pos_iff.mpr hn) hh
    rintro ⟨w,hw,rfl⟩
    refine ⟨?_,Complex.exp_ne_zero _⟩
    have he := Real.exp_lt_exp.mpr hw
    simpa [Complex.norm_exp,Real.exp_log hp] using he
  rw [he]
  exact ((convex_halfSpace_re_lt _).isPathConnected ⟨(Real.log R - 1 : ℝ),by simp⟩).image' Complex.continuous_exp.continuousOn

namespace Data

variable (H : Data E r) (s : E) (g : E → ℂ → ℂ)

def EndMap : Prop := ∀ᶠ t in 𝓝 ((0:ℂ),s), t.1 ≠ 0 →
  AnalyticAt ℂ (Function.uncurry g) (t.2,t.1) ∧ g t.2 t.1 ∈ H.D t.2

structure Link (T : ℂ × E → Mat r) : Prop where
  center : ∀ᶠ z in 𝓝[≠] (0:ℂ), T (z,s) = 1
  solves : ∀ᶠ t in 𝓝 ((0:ℂ),s), t.1 ≠ 0 → (T t).det ≠ 0 ∧ AnalyticAt ℂ T t ∧
    Between (pull (g s) (H.coeff s)) (pull (g t.2) (H.coeff t.2)) (fun z => T (z,t.2)) t.1 ∧
    ∃ M, H.reaches s (g s t.1) M ∧ H.reaches t.2 (g t.2 t.1) (T t * M)

variable {H s g}

theorem analytic_localA {y : E} {z : ℂ} (hg : AnalyticAt ℂ (Function.uncurry g) (y,z))
    (ha : AnalyticAt ℂ H.A (y,g y z)) : AnalyticAt ℂ (H.localA g) (y,z) := by
  let L : (E × ℂ →L[ℂ] ℂ) →L[ℂ] ℂ := ContinuousLinearMap.apply ℂ ℂ (0,1)
  have h : AnalyticAt ℂ (fun t : E × ℂ => deriv (g t.1) t.2) (y,z) := by
    apply ((L.analyticAt _).comp hg.fderiv).congr
    filter_upwards [hg.eventually_analyticAt] with t ht
    have hd : HasDerivAt (fun z : ℂ => (t.1,z)) (0,1) t.2 :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
    exact (ht.differentiableAt.hasFDerivAt.comp_hasDerivAt _ hd).deriv.symm
  exact h.fun_smul (ha.comp_of_eq (analyticAt_fst.prod hg) rfl)

theorem Regular.exists_reached (h : H.Regular s) [PathConnectedSpace (H.D s)] {z : ℂ} (hz : z ∈ H.D s) :
    ∃ M, H.reaches s z M :=
  ⟨_,reach_move h.fibers.self_of_nhds.1 (PathConnectedSpace.somePath (⟨H.x,h.mem⟩ : H.D s) ⟨z,hz⟩) (H.L s)⟩

theorem Regular.exists_link (h : H.Regular s) [PathConnectedSpace (H.D s)] (hg : H.EndMap s g)
    (hr : ∀ᶠ y in 𝓝 s, Returns (H.D y) (H.coeff y) H.x (H.L y) Γ) :
    ∃ T, H.Link s g T := by
  obtain ⟨U,hU,V,hV,hg⟩ := mem_nhds_prod_iff.mp hg
  obtain ⟨a,ha,hb⟩ := Metric.mem_nhds_iff.mp hU
  let D := ball (0:ℂ) a \ {0}
  haveI : PathConnectedSpace D := isPathConnected_iff_pathConnectedSpace.mp (connected_disk ha)
  let x := Classical.choice (inferInstance : Nonempty D)
  have hk (y : E) (hy : y ∈ V) (z : ℂ) (hz : z ∈ D) :
      AnalyticAt ℂ (Function.uncurry g) (y,z) ∧ g y z ∈ H.D y :=
    hg (show (z,y) ∈ U ×ˢ V from ⟨hb hz.1,hy⟩) hz.2
  have he : ∀ᶠ y in 𝓝 s, AnalyticOnNhd ℂ (g y) D ∧ MapsTo (g y) D (H.D y) := by
    filter_upwards [hV] with y hy
    exact ⟨fun z hz => (hk y hy z hz).1.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl,
      fun z hz => (hk y hy z hz).2⟩
  have hu : ∀ᶠ y in 𝓝 s, ∀ z ∈ D, AnalyticAt ℂ (H.localA g) (y,z) := by
    filter_upwards [hV,h.analytic] with y hy ha z hz
    exact analytic_localA (hk y hy z hz).1 (ha _ (hk y hy z hz).2)
  obtain ⟨M,hM⟩ := h.exists_reached (he.self_of_nhds.2 x.property)
  obtain ⟨T,ht,hs⟩ := h.comparison (x:=x) (isOpen_ball.sdiff isClosed_singleton) he hu hr
    ((hk s (mem_of_mem_nhds hV) x.val x.property).1.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl) hM
  refine ⟨T,?_,?_⟩
  · filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds 0 ha),self_mem_nhdsWithin] with z hz hn
    exact ht z ⟨hz,hn⟩
  have ha' := h.fibers.self_of_nhds.1
  obtain ⟨he,hf⟩ := he.self_of_nhds
  filter_upwards [(continuous_fst.tendsto ((0:ℂ),s)).eventually (ball_mem_nhds 0 ha),
    (continuous_snd.tendsto ((0:ℂ),s)).eventually hs] with t hz hy hn
  let z : D := ⟨t.1,hz,hn⟩
  have hh := reach_move (analytic_pull he hf ha') (PathConnectedSpace.somePath x z) M
  obtain ⟨hd,ha,hT,hv⟩ := hy t.1 z.property
  exact ⟨hd,ha,hT,_,Reach.trans ha' hM (hh.pull he hf ha'),hv _ hh⟩

end Data
end
end ZilberPink.Fuchsian.BoundaryFamily
