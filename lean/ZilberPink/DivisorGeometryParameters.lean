import ZilberPink.DivisorGeometryCube
import ZilberPink.DivisorGeometryRemovable
import ZilberPink.PlotLift

/-!
# A boundary contained in coordinate divisors

A local plot with a holomorphic recovery map suffices.
Only containment in the union of coordinate hyperplanes
is required. Some or all of the coordinate divisors
may contain points of the open base.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set Filter PuncturedCube
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n d : ℕ} {M : ProjectiveModel X n}
    {U : Set X} {ho : IsOpen U} {x : X}

def CoordinateBoundary (M : ProjectiveModel X n) (U : Set X) : Prop :=
  ∀ x ∉ U, ∃ (d : ℕ) (A : M.LocalPlot univ x d),
    ∀ᶠ t in 𝓝 0, (∀ i, t i ≠ 0) → A.g t ∈ U

theorem CoordinateBoundary.parameters (h : M.CoordinateBoundary U) (hx : x ∉ U)
    {W : Set X} (hW : M.Near x (· ∈ W)) :
    ∃ (d : ℕ) (g : Vec d → X), g 0 = x ∧
      (∀ t ∈ Metric.ball (0 : Vec d) 1, M.Plot (fun s => g (t+s))) ∧
      MapsTo g (region d) (U ∩ W) ∧
      ∀ P : X → Prop, (∀ᶠ t in 𝓝 0, P (g t)) → M.Near x P := by
  obtain ⟨d,A,hA⟩ := h x hx
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp (A.plot.eventually_plot.and
    (hA.and (A.plot.eventually_of_near (A.center.symm ▸ hW))))
  let c : ℂ := ε
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
  let f := fun t : Vec d => c • t
  let g := A.g ∘ f
  have hf (t) (ht : t ∈ Metric.ball 0 1) : f t ∈ Metric.ball 0 ε := by
    rw [mem_ball_zero_iff,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hε]
    simpa using mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp ht) hε
  refine ⟨d,g,by simp [g,f,A.center],?_,?_,?_⟩
  · intro t ht
    let q := fun s : Vec d => f (t+s)
    have ha : AnalyticAt ℂ q 0 := by
      have hc : AnalyticAt ℂ (fun _ : Vec d => c) 0 := analyticAt_const
      have hq : AnalyticAt ℂ (fun s : Vec d => t+s) 0 := analyticAt_const.add analyticAt_id
      exact hc.smul hq
    have hq : q 0 = f t := by simp [q]
    exact (hq.symm ▸ (hb (hf t ht)).1).comp_at ha
  · intro t ht
    have h : t ∈ Metric.ball 0 1 := mem_ball_zero_iff.mpr ((pi_norm_lt_iff zero_lt_one).mpr fun i => (ht i).2)
    obtain ⟨_,hu,hw⟩ := hb (hf t h)
    exact ⟨hu (fun i => mul_ne_zero hc (ht i).1),hw⟩
  intro P hP
  apply A.near_of_eventually
  have ht : Tendsto (fun t : Vec d => c⁻¹ • t) (𝓝 0) (𝓝 0) := by
    simpa only [smul_zero] using (show Continuous (fun t : Vec d => c⁻¹ • t) by fun_prop).tendsto 0
  simpa only [g,f,Function.comp_apply,smul_inv_smul₀ hc] using ht.eventually hP

noncomputable def openValue (U : Set X) [Nonempty U] (x : X) : U := by
  classical
  exact if h : x ∈ U then ⟨x,h⟩ else Classical.arbitrary _

omit [TopologicalSpace X] in
theorem openValue_eq [Nonempty U] (u : U) : openValue U u.val = u := dif_pos u.property

omit [TopologicalSpace X] in
theorem val_openValue [Nonempty U] (h : x ∈ U) : (openValue U x).val = x :=
  congrArg Subtype.val (openValue_eq ⟨x,h⟩)

theorem Plot.openValue [Nonempty U] {g : Vec d → X} (h : M.Plot g) (hu : g 0 ∈ U) :
    (M.restrictOpen ho).Plot (openValue U ∘ g) := by
  have he := (h.eventually_of_near (M.near_of_isOpen ho hu)).mono fun _ h => val_openValue h
  obtain ⟨j,hj,ha⟩ := h
  refine ⟨j,(hj.and he).mono fun t h => ?_,ha.congr (he.mono fun _ h => congrArg (M.chart j) h.symm)⟩
  change M.rep (ProjectiveModel.openValue U (g t)).val j ≠ 0
  rw [h.2]
  exact h.1

theorem continuousAt_openValue [Nonempty U] (ho : IsOpen U) (hu : x ∈ U) :
    ContinuousAt ((M.restrictOpen ho).point ∘ openValue U ∘ M.value) (M.point x) := by
  apply (M.sameCoordinates_restrictOpen ho).isEmbedding_points.isInducing.continuousAt_iff.mpr
  apply continuousAt_id.congr_of_eventuallyEq
  filter_upwards [(ho.preimage M.continuous_value).eventually_mem hu] with t ht
  exact congrArg M.point (val_openValue ht)

end ZilberPink.Coordinates.ProjectiveModel
