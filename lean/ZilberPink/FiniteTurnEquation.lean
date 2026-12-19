import ZilberPink.FiniteTurnDomain

/-!
# An equation for the escaping set in crossing coordinates

Near the origin the escaping set is the union of those
coordinate hyperplanes with infinite-order action.
-/

namespace ZilberPink.Coordinates.Variation.PartialPeriodExtension

open Set Filter PuncturedCube ProjectiveModel
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n d r : ℕ} {M : ProjectiveModel X n}
    {U : Set X} [IrreducibleSpace U] {ho : IsOpen U} {V : Variation (M.restrictOpen ho) r}
    {hs : (M.restrictOpen ho).Smooth} {z : U} {Γ : Subgroup (RationalChange r)}
    {hΓ : V.monodromyGroup z ≤ Γ} (E : V.PartialPeriodExtension hs hΓ) (hl : V.DomainLevel hs z Γ)
    {g : Vec d → X}

include hl in
theorem exists_face_equation (hg : M.Plot g) (hu : ∀ᶠ t in 𝓝 0, (∀ i, t i ≠ 0) → g t ∈ U) :
    ∃ I : Finset (Fin d), ∀ᶠ t in 𝓝 0, M.point (g t) ∈ E.B ↔ ∀ i ∈ I, t i ≠ 0 := by
  classical
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp (hg.eventually_plot.and hu)
  let c : ℂ := ε
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
  let f := fun t : Vec d => c • t
  let a := g ∘ f
  have hf {t} (ht : ‖t‖ < 1) : f t ∈ Metric.ball 0 ε := by
    rw [mem_ball_zero_iff,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hε]
    simpa using mul_lt_mul_of_pos_left ht hε
  have hplot {t} (ht : ‖t‖ < 1) : M.Plot (fun s => a (t+s)) := by
    let q := fun s : Vec d => f (t+s)
    have hc : AnalyticAt ℂ (fun _ : Vec d => c) 0 := analyticAt_const
    have hq : AnalyticAt ℂ (fun s : Vec d => t+s) 0 := analyticAt_const.add analyticAt_id
    have ha : AnalyticAt ℂ q 0 := hc.smul hq
    have he : q 0 = f t := by simp [q]
    exact (he.symm ▸ (hb (hf ht)).1).comp_at ha
  have ha : MapsTo a (region d) U := by
    intro t ht
    exact (hb (hf ((pi_norm_lt_iff zero_lt_one).mpr fun i => (ht i).2))).2 (fun i => mul_ne_zero hc (ht i).1)
  have h : Holomorphic (M.restrictOpen ho) (openValue U ∘ a) := by
    intro t ht
    have ht' := (pi_norm_lt_iff zero_lt_one).mpr fun i => (ht i).2
    exact (hplot ht').openValue (by simpa only [add_zero] using ha ht)
  let I := Finset.univ.filter fun i => ¬ IsOfFinOrder (V.turnAt h i)
  have ht : ∀ᶠ t in 𝓝 0, M.point (a t) ∈ E.B ↔ ∀ i ∈ I, t i ≠ 0 := by
    filter_upwards [Metric.ball_mem_nhds 0 zero_lt_one] with t ht
    have hn := mem_ball_zero_iff.mp ht
    have hd : ContinuousAt (fun y => y-t) t := continuousAt_id.sub continuousAt_const
    have hb : ContinuousAt (M.point ∘ a) t := by
      simpa only [Function.comp_def,add_sub_cancel] using (hplot hn).continuousAt_point.comp_of_eq hd (sub_self t)
    rw [E.mem_iff_face_turns hl ha h hn hb]
    constructor
    · exact fun ht i hi hz => (Finset.mem_filter.mp hi).2 (ht i hz)
    intro ht i hi
    by_contra h'
    exact ht i (Finset.mem_filter.mpr ⟨Finset.mem_univ i,h'⟩) hi
  have hl : Tendsto (fun t : Vec d => c⁻¹ • t) (𝓝 0) (𝓝 0) := by
    simpa only [smul_zero] using (show Continuous (fun t : Vec d => c⁻¹ • t) by fun_prop).tendsto 0
  refine ⟨I,?_⟩
  filter_upwards [hl.eventually ht] with t ht
  rw [show a (c⁻¹ • t) = g t by rw [show a (c⁻¹ • t) = g (c • (c⁻¹ • t)) from rfl,smul_inv_smul₀ hc]] at ht
  simpa only [Pi.smul_apply,smul_eq_mul,mul_ne_zero_iff,and_iff_right (inv_ne_zero hc)] using ht

end ZilberPink.Coordinates.Variation.PartialPeriodExtension
