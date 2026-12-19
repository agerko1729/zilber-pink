import ZilberPink.QCAnalytic
import ZilberPink.QTOrder

/-!
# Density on a holomorphic chart

The curve begins at the origin in the chart. Its limiting
point also lies inside the chart. Analytic continuation
along the positive real ray brings a germ at the origin
within reach of the Taylor series at the limiting point.
-/

namespace ZilberPink.Separation.Curve

open Filter Set Metric MvPolynomial
open scoped Topology

variable {d n : ℕ} {s : ℂ} {U : Set (Point d)}

theorem eqOn_of_arc (hs : s ≠ 0) (hu : IsPreconnected U) (hcenter : s • (-(1 : Point d)) ∈ U)
    (hray : ∀ t : ℝ, 0 ≤ t → arc d s t ∈ U) {f : Point d → ℂ} (hf : AnalyticOnNhd ℂ f U)
    (he : ∀ᶠ z in 𝓝 0, f (arc d s z) = 0) : EqOn f (fun _ => 0) U := by
  let R := (fun t : ℝ => (t : ℂ)) '' Ici 0
  have hR : IsPreconnected R := isPreconnected_Ici.image _ Complex.continuous_ofReal.continuousOn
  have h₀ : (0 : ℂ) ∈ R := ⟨0,by simp,by simp⟩
  have ha : AnalyticOnNhd ℂ (f ∘ arc d s) R := by
    rintro _ ⟨t,ht,rfl⟩
    exact (hf _ (hray t ht)).comp (analytic_arc d s t)
  have hh : EqOn (f ∘ arc d s) (fun _ => 0) R :=
    ha.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hR h₀ he
  let F : Point d → Point d := fun x => s • (x-1)
  have hF : AnalyticAt ℂ F 0 :=
    (show AnalyticAt ℂ (fun _ : Point d => s) 0 from analyticAt_const).smul
      (analyticAt_id.sub (show AnalyticAt ℂ (fun _ : Point d => (1 : Point d)) 0 from analyticAt_const))
  have hx : ∀ᶠ x in 𝓝 0, f (F x) = 0 := by
    apply unique_path ((hf _ hcenter).comp_of_eq hF (by simp [F]))
    exact (eventually_ge_atTop 0).mono fun t ht => hh ⟨t,ht,rfl⟩
  have hinv : Tendsto (fun x : Point d => s⁻¹ • x + 1) (𝓝 (s • (-1))) (𝓝 0) := by
    have h : ContinuousAt (fun x : Point d => s⁻¹ • x + 1) (s • (-1)) := by fun_prop
    simpa [hs] using h.tendsto
  apply hf.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hu hcenter
  filter_upwards [hinv.eventually hx] with x hx
  simpa [F,hs] using hx

def DenseChart (S : Set (Point n)) (g : Point d → Point n) : Prop :=
  ∀ p : MvPolynomial (Fin n) ℂ, (∀ j, IsAlgebraic ℚ (p.coeff j)) →
    (∀ᶠ x in 𝓝 0, eval (g x) p = 0) → ∀ y ∈ S, eval y p = 0

theorem exists_dense_arc {S : Set (Point n)} {g : Point d → Point n}
    (hg : AnalyticAt ℂ g 0) (hd : DenseChart S g) (hU : U ∈ 𝓝 0) :
    ∃ (s : ℚ) (δ : ℝ), 0 < s ∧ 0 < δ ∧
      (∀ t : ℝ, 0 ≤ t → ∀ w ∈ ball (1 : ℂ) δ, arc d s ((t : ℂ)*w) ∈ U) ∧
      GermDense S (g ∘ arc d s) := by
  obtain ⟨r,hr,hh⟩ := Metric.mem_nhds_iff.mp (inter_mem hU hg.eventually_analyticAt)
  obtain ⟨s,δ,hs,hδ,h₀,h⟩ := exists_scale (ball_mem_nhds (0 : Point d) hr)
  refine ⟨s,δ,hs,hδ,fun t ht w hw => (hh (h t ht w hw)).1,?_⟩
  have hray (t : ℝ) (ht : 0 ≤ t) : arc d s t ∈ ball 0 r := by
    simpa only [mul_one] using h t ht 1 (mem_ball_self hδ)
  intro p hp he
  apply hd p hp
  have ha : AnalyticOnNhd ℂ (fun x => eval (g x) p) (ball 0 r) :=
    fun x hx => AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp (hh hx).2) p
  have hz := eqOn_of_arc (by exact_mod_cast hs.ne') (convex_ball 0 r).isPreconnected h₀ hray ha he
  exact Filter.mem_of_superset (ball_mem_nhds _ hr) hz

end ZilberPink.Separation.Curve
