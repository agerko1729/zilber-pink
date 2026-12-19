import ZilberPink.NPMaximum
import ZilberPink.FlatFlag
import ZilberPink.SheetDescent

/-!
# Propagating a maximum

In a smooth chart, local constancy on every curve germ
through nearby points gives local constancy in the chart.
Apply this to the locus attaining the global maximum.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set Filter Metric
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ}
    (M : ProjectiveModel X n) (hs : M.Smooth)
include hs

theorem near_of_curve_iff {P : X → Prop} {x : X} (hx : P x)
    (h : M.Near x (fun y => ∀ f : Vec 1 → X, M.Plot f → f 0 = y → ∀ᶠ t in 𝓝 0, P (f t) ↔ P y)) :
    M.Near x P := by
  obtain ⟨A⟩ := hs.2.exists_local_plot x
  have hn := A.plot.eventually_of_near (A.center.symm ▸ h)
  obtain ⟨ε, he, hu⟩ := Metric.mem_nhds_iff.mp (A.plot.eventually_plot.and hn)
  apply A.near_of_eventually
  filter_upwards [ball_mem_nhds _ he] with v hv
  let S := closedBall (0 : ℂ) 1
  letI : PreconnectedSpace S := Subtype.preconnectedSpace (convex_closedBall _ _).isPreconnected
  let H := fun z : S => P (A.g (z.val • v))
  have hl : IsLocallyConstant H := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro z
    have hz : z.val • v ∈ ball 0 ε := by
      rw [mem_ball, dist_zero_right, norm_smul]
      have hb : ‖z.val‖ ≤ 1 := by simpa only [S, mem_closedBall, dist_zero_right] using z.property
      exact (mul_le_of_le_one_left (norm_nonneg _) hb).trans_lt (by simpa using hv)
    let q := fun t : Vec 1 => (z.val + t 0) • v
    have hf : AnalyticAt ℂ (fun t : Vec 1 => z.val + t 0) 0 :=
      analyticAt_const.fun_add (analyticAt_pi_iff.mp analyticAt_id 0)
    have hq : AnalyticAt ℂ q 0 := hf.smul analyticAt_const
    have h₀ : q 0 = z.val • v := by simp [q]
    have hp : M.Plot (A.g ∘ q) := Plot.comp_at (by rw [h₀]; exact (hu hz).1) hq
    have hg := (hu hz).2 _ hp (congrArg A.g h₀)
    let c := fun (w : S) (_ : Fin 1) => w.val - z.val
    have hc : Tendsto c (𝓝 z) (𝓝 0) := by
      have he : c z = 0 := funext fun _ => sub_self _
      have hh : Continuous c := continuous_pi fun _ => continuous_subtype_val.sub continuous_const
      simpa only [he] using hh.tendsto z
    filter_upwards [hc.eventually hg] with w hw
    have he : q (c w) = w.val • v := by simp [q, c]
    exact propext (by simpa only [H, Function.comp_apply, he] using hw)
  have hh := hl.apply_eq_of_preconnectedSpace (⟨1, by simp [S]⟩ : S) (⟨0, by simp [S]⟩ : S)
  have hi : P (A.g v) = P x := by simpa only [H, one_smul, zero_smul, A.center] using hh
  exact hi.mpr hx

theorem constant_of_plot_max {u : X → ℝ} (hc : Continuous (u ∘ M.value)) (hb : ∃ C, ∀ x, u x ≤ C)
    (hm : M.PlotMaximum univ u) (x y : X) : u x = u y := by
  obtain ⟨z, hmax⟩ := M.exists_maximum_of_plot_max hc hb (fun f hf => hm f hf (Eventually.of_forall fun _ => mem_univ _))
  have hg (t : X) (f : Vec 1 → X) (hf : M.Plot f) (he : f 0 = t) :
      ∀ᶠ v in 𝓝 0, u (f v) = u z ↔ u t = u z := by
    by_cases ht : u t = u z
    · have hh : IsLocalMax (fun v => u (f v) + (0 : ℂ).re) 0 := by
        exact Eventually.of_forall fun v => by simp only [Complex.zero_re, add_zero, he, ht]; exact hmax _
      have hh' := hm f hf (Eventually.of_forall fun _ => mem_univ _) (fun _ => 0) analyticAt_const hh
      filter_upwards [hh'] with v hv
      simp only [Complex.zero_re, add_zero, he, ht] at hv
      exact iff_of_true hv ht
    have hcf : ContinuousAt (u ∘ f) 0 := hc.continuousAt.comp hf.continuousAt_point
    exact (hcf.eventually_ne (by simpa only [Function.comp_apply, he] using ht)).mono fun _ hu => iff_of_false hu ht
  let A := {t | (u ∘ M.value) t = u z}
  have ho : IsOpen A := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    apply (M.eventually_point_iff (M.value t) (· ∈ A)).mpr
    exact M.near_of_curve_iff hs (P := fun w => u w = u z) ht (M.near_of_forall _ hg)
  letI : PreconnectedSpace M.Points := M.preconnectedSpace_points_iff.mpr M.classicallyConnected
  have ha : A = univ := (isClopen_iff.mp ⟨isClosed_eq hc continuous_const, ho⟩).resolve_left
    (show A.Nonempty from ⟨M.point z, rfl⟩).ne_empty
  have he (t : X) : u t = u z := show M.point t ∈ A from ha.symm ▸ mem_univ _
  exact (he x).trans (he y).symm

end ZilberPink.Coordinates.ProjectiveModel
