import ZilberPink.AnalyticBoundary
import ZilberPink.AnalyticTranslation
import ZilberPink.CountableRemovable
import ZilberPink.ThinDirections

/-!
# Extension across thin images

For a generic direction the line through the center meets the
exceptional set at only countably many parameters, so a small
circle misses it. Translating the Cauchy integral over this
circle yields a holomorphic germ. A generic translation also
meets the exceptional set at only countably many parameters,
where one-variable removability applies.
-/

namespace ZilberPink.Coordinates

open Set Filter TopologicalSpace Metric Weierstrass
open scoped Topology

variable {k : ℕ} {T : Set (Vec k)}

namespace ThinImage

variable {x : Vec k} {f : Vec k → ℂ} {C : ℝ}

private theorem line_mem {v y : Vec k} {r : ℝ} (hv : ‖v‖ < r / 2)
    (hy : y ∈ ball x (r / 2)) {z : ℂ} (hz : ‖z‖ ≤ 1) : y + z • v ∈ ball x r := by
  have hb : ‖z • v‖ ≤ ‖v‖ := by
    rw [norm_smul]
    simpa using mul_le_mul_of_nonneg_right hz (norm_nonneg v)
  rw [mem_ball, dist_eq_norm] at hy ⊢
  rw [show y + z • v - x = (y - x) + z • v by abel]
  linarith [norm_add_le (y - x) (z • v)]

/-- Boundedness and ambient analyticity away from a thin image
suffice. The extension agrees even at points of continuity
inside the exceptional set. -/
theorem removable (h : ThinImage T) (ha : ∀ᶠ y in 𝓝 x, y ∉ T → AnalyticAt ℂ f y)
    (hb : ∀ᶠ y in 𝓝 x, y ∉ T → ‖f y‖ ≤ C) :
    ∃ g, AnalyticAt ℂ g x ∧ ∀ᶠ y in 𝓝 x, ContinuousAt f y → g y = f y := by
  obtain ⟨r, hr, hf⟩ := Metric.mem_nhds_iff.mp (ha.and hb)
  obtain ⟨v, hc, hv⟩ := (dense_of_mem_residual (h.residual_directions x)).exists_mem_open
    isOpen_ball (show (ball (0 : Vec k) (r / 2)).Nonempty from ⟨0, mem_ball_self (half_pos hr)⟩)
  have hv' : ‖v‖ < r / 2 := by simpa using hv
  obtain ⟨s, hs, hs₀, hs₁⟩ := ((hc.image norm).dense_compl ℝ).exists_mem_open
    isOpen_Ioo (nonempty_Ioo.mpr (show (0 : ℝ) < 1 from zero_lt_one))
  have hp (z : ℂ) (hz : z ∈ sphere 0 s) : AnalyticAt ℂ f (x + z • v) := by
    have hz' : ‖z‖ = s := by simpa using hz
    apply (hf (line_mem hv' (mem_ball_self (half_pos hr)) (hz'.le.trans hs₁.le))).1
    exact fun he => hs ⟨z, he, hz'⟩
  have hnear : ∀ᶠ y in 𝓝 x, ∀ z ∈ sphere (0 : ℂ) s, AnalyticAt ℂ f (y + z • v) := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    intro z hz
    have ht : ContinuousAt (fun q : Vec k × ℂ => q.1 + q.2 • v) (x, z) := by fun_prop
    exact ht.tendsto.eventually (hp z hz).eventually_analyticAt
  let p : C(Boundary s, Vec k) := ⟨fun z => x + z.val • v, by fun_prop⟩
  obtain ⟨H, hH, he⟩ := ComplexGerms.analytic_translation p (fun z => hp z.val z.property)
  let L := cauchyIntegral hs₀.le
  let u := Ring.inverse (coordinate s - (0 : ℂ) • 1)
  let g := fun y => L (H (y - x) * u)
  have hsub : AnalyticAt ℂ (fun y : Vec k => y - x) x := analyticAt_id.sub analyticAt_const
  have hht : Tendsto (fun y : Vec k => y - x) (𝓝 x) (𝓝 0) := by
    simpa only [sub_self] using hsub.continuousAt.tendsto
  have hg : AnalyticAt ℂ g x :=
    (L.analyticAt _).comp ((hH.comp_of_eq hsub (sub_self x)).mul analyticAt_const)
  let W := {y : Vec k | y ∉ T ∧ {t : ℂ | y + t • v ∈ T}.Countable}
  have hd : Dense W := dense_of_mem_residual (inter_mem h.meagre (h.residual_translates v))
  have heq : ∀ᶠ y in 𝓝 x, y ∈ W → g y = f y := by
    filter_upwards [ball_mem_nhds x (half_pos hr), hnear, hht.eventually he] with y hy hne he hW
    let q := fun z : ℂ => y + z • v
    have hq₀ : q 0 = y := by simp [q]
    have hq (z : ℂ) (hz : z ∈ ball 0 1) : q z ∈ ball x r :=
      line_mem hv' hy (by simpa using (mem_ball.mp hz).le)
    have hqa (z : ℂ) : AnalyticAt ℂ q z := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
    have hfa : AnalyticOnNhd ℂ (f ∘ q) (ball 0 1 \ q ⁻¹' T) :=
      fun z hz => ((hf (hq z hz.1)).1 hz.2).comp (hqa z)
    obtain ⟨F, hF, hFg⟩ := ComplexGerms.removable_countable isOpen_ball hW.2 hfa
      (fun z hz => (hf (hq z hz.1)).2 hz.2)
    have hF₀ : F 0 = f y := by
      have hh : (0 : ℂ) ∈ ball 0 1 \ q ⁻¹' T :=
        ⟨mem_ball_self zero_lt_one, by simpa [hq₀] using hW.1⟩
      simpa [hq₀] using hFg 0 (hfa _ hh).continuousAt
    have hbd (z : Boundary s) : H (y - x) z = F z.val := by
      rw [he z, hFg z.val ((hne z.val z.property).comp_of_eq (hqa z.val) rfl).continuousAt]
      change f (y - x + (x + z.val • v)) = f (y + z.val • v)
      rw [← add_assoc, sub_add_cancel]
    rw [← hF₀]
    exact (boundary_formula hs₀.le (hF.differentiableOn.mono (closedBall_subset_ball hs₁))
      (by simpa using hs₀) (H (y - x)) hbd).symm
  refine ⟨g, hg, ?_⟩
  filter_upwards [hg.eventually_analyticAt, eventually_eventually_nhds.mpr heq] with y hy hy' hf
  apply tendsto_nhds_unique_of_frequently_eq hy.continuousAt.tendsto hf.tendsto
  exact ((mem_closure_iff_frequently.mp (hd y)).and_eventually hy').mono (fun _ h => h.2 h.1)

/-- A locally bounded function holomorphic on the complement
of an exceptional set contained in a thin image extends at
every point of the open domain. -/
theorem extends_at (h : ThinImage T) {U E : Set (Vec k)} (ho : IsOpen U)
    (he : E ⊆ T) (ha : AnalyticOnNhd ℂ f (U \ E)) (hx : x ∈ U)
    (hb : ∀ᶠ y in 𝓝 x, y ∈ U \ E → ‖f y‖ ≤ C) :
    ∃ g, AnalyticAt ℂ g x ∧ ∀ᶠ y in 𝓝 x, y ∈ U \ E → g y = f y := by
  have hr : ∀ᶠ y in 𝓝 x, y ∉ T → y ∈ U \ E :=
    (ho.eventually_mem hx).mono (fun _ hy hn => ⟨hy, fun hh => hn (he hh)⟩)
  obtain ⟨g, hg, heq⟩ := h.removable (hr.mono fun y h hn => ha y (h hn))
    ((hr.and hb).mono fun _ h hn => h.2 (h.1 hn))
  exact ⟨g, hg, heq.mono fun y h hy => h (ha _ hy).continuousAt⟩

/-- These local extensions agree on overlaps by continuity
from the dense complement. -/
theorem exists_analytic_extension (h : ThinImage T) {U E : Set (Vec k)} (ho : IsOpen U)
    (he : E ⊆ T) (ha : AnalyticOnNhd ℂ f (U \ E))
    (hb : ∀ x ∈ U, ∃ C : ℝ, ∀ᶠ y in 𝓝 x, y ∈ U \ E → ‖f y‖ ≤ C) :
    ∃ g, AnalyticOnNhd ℂ g U ∧ EqOn g f (U \ E) := by
  have hd : Dense Eᶜ := dense_of_mem_residual (h.meagre.mono he)
  let g := fun z => limUnder (𝓝[Eᶜ] z) f
  have heq (z) (F : Vec k → ℂ) (hF : ContinuousAt F z) (hfg : F =ᶠ[𝓝[Eᶜ] z] f) :
      g z = F z := by
    letI := mem_closure_iff_nhdsWithin_neBot.mp (hd z)
    exact (hF.continuousWithinAt.tendsto.congr' hfg).limUnder_eq
  refine ⟨g, ?_, fun z hz => heq z f (ha z hz).continuousAt .rfl⟩
  intro x hx
  obtain ⟨C, hc⟩ := hb x hx
  obtain ⟨G, hg, he'⟩ := h.extends_at ho he ha hx hc
  apply hg.congr
  filter_upwards [hg.eventually_analyticAt, ho.eventually_mem hx, eventually_eventually_nhds.mpr he']
    with z hz hz' hh
  symm
  apply heq _ _ hz.continuousAt
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hz'), self_mem_nhdsWithin,
    hh.filter_mono nhdsWithin_le_nhds] with y hy hy' hh
  exact hh ⟨hy, hy'⟩

end ThinImage
end ZilberPink.Coordinates
