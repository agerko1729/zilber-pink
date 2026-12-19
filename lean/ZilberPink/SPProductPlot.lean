import ZilberPink.SPSmooth
import ZilberPink.InjectiveSection

/-! # Immersed local plots in a product subvariety -/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set Filter HodgeSum Segre
open scoped Topology

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T] {n m d e : ℕ}
    {M : ProjectiveModel X n} {N : ProjectiveModel T m} {Z : Subvariety X} {Y : Subvariety T} {x : X} {y : T}

theorem ImmersedPlot.eventually_parameters (A : M.ImmersedPlot Z x d) :
    ∀ᶠ t in 𝓝 0, A.q (M.chart A.j (A.g t)) = t := by
  have ha := A.plot.analytic_chart A.chart.self_of_nhds
  obtain ⟨π, U, hU, hi⟩ := exists_injective_projection ha A.immersed
  have ht : Tendsto (A.q ∘ M.chart A.j ∘ A.g) (𝓝 0) (𝓝 0) := by
    have h := A.analytic.comp_of_eq ha (congrArg (M.chart A.j) A.center)
    simpa only [Function.comp_apply, A.center, A.origin] using h.continuousAt.tendsto
  have hn : M.Near (A.g 0) (fun u => u ∈ (Z : Set X) →
      M.rep u A.j ≠ 0 ∧ A.g (A.q (M.chart A.j u)) = u) := by rw [A.center]; exact A.recovers
  filter_upwards [hU, ht.eventually hU, A.plot.eventually_of_near hn, A.lands]
    with t hu hv he hz
  exact hi hv hu (congrArg (π ∘ M.chart A.j) (he hz).2)

private theorem immersion_of_left_inverse {f : Vec d → Vec n} {q : Vec n → Vec d}
    (hf : AnalyticAt ℂ f 0) (hq : AnalyticAt ℂ q (f 0)) (he : q ∘ f =ᶠ[𝓝 0] id) :
    Function.Injective (fderiv ℂ f 0) := by
  have hi : Function.Injective (fderiv ℂ (q ∘ f) 0) := by
    rw [he.fderiv_eq, fderiv_id]
    exact Function.injective_id
  rw [fderiv_comp 0 hq.differentiableAt hf.differentiableAt] at hi
  exact fun _ _ h => hi (congrArg (fderiv ℂ q (f 0)) h)

theorem ImmersedPlot.exists_product (A : M.ImmersedPlot Z x d) (B : N.ImmersedPlot Y y e) :
    Nonempty ((M.segre N).ImmersedPlot (M.productVariety N Z Y) ⟨x,y⟩ (d+e)) := by
  let K := M.segre N
  let i := index A.j B.j
  let b : M.Product N := ⟨x,y⟩
  let g : Vec (d+e) → M.Product N := fun t => ⟨A.g (left t), B.g (right t)⟩
  let q : Vec (n*m) → Vec (d+e) := fun v => Fin.append (A.q (col B.j v)) (B.q (row A.j v))
  have hg₀ : g 0 = b := Product.ext A.center B.center
  have h₁ : AnalyticAt ℂ (left : Vec (d+e) → Vec d) 0 := analyticAt_restrict _ _
  have h₂ : AnalyticAt ℂ (right : Vec (d+e) → Vec e) 0 := analyticAt_restrict _ _
  have ht₁ : Tendsto (left : Vec (d+e) → Vec d) (𝓝 0) (𝓝 0) := h₁.continuousAt
  have ht₂ : Tendsto (right : Vec (d+e) → Vec e) (𝓝 0) (𝓝 0) := h₂.continuousAt
  have hi : ∀ᶠ t in 𝓝 0, K.rep (g t) i ≠ 0 := by
    filter_upwards [ht₁.eventually A.chart, ht₂.eventually B.chart] with t hu hv
    exact (M.segre_nonzero_iff N).mpr ⟨hu, hv⟩
  have hF : AnalyticAt ℂ (K.chart i ∘ g) 0 := by
    have ha := (A.plot.analytic_chart A.chart.self_of_nhds).comp_of_eq h₁ rfl
    have hb := (B.plot.analytic_chart B.chart.self_of_nhds).comp_of_eq h₂ rfl
    exact (analyticAt_tensor ha hb).congr (.of_forall fun t => (M.segre_chart N (g t) A.j B.j).symm)
  have equiv (u : M.Product N) (hu : K.rep u i ≠ 0) :
      q (K.chart i u) = Fin.append (A.q (M.chart A.j u.fst)) (B.q (N.chart B.j u.snd)) := by
    obtain ⟨hl, hr⟩ := (M.segre_nonzero_iff N).mp hu
    exact congrArg₂ Fin.append (congrArg A.q (M.segre_chart_col N hr)) (congrArg B.q (M.segre_chart_row N hl))
  have H : K.rep b i ≠ 0 := hg₀ ▸ hi.self_of_nhds
  obtain ⟨hl, hr⟩ := (M.segre_nonzero_iff N).mp H
  have hq : AnalyticAt ℂ q (K.chart i b) :=
    analyticAt_append
      (A.analytic.comp_of_eq (analyticAt_restrict (fun j => index j B.j) _) (M.segre_chart_col N hr))
      (B.analytic.comp_of_eq (analyticAt_restrict (index A.j) _) (M.segre_chart_row N hl))
  have he : q ∘ (K.chart i ∘ g) =ᶠ[𝓝 0] id := by
    filter_upwards [hi, ht₁.eventually A.eventually_parameters, ht₂.eventually B.eventually_parameters]
      with t ht hl hr
    change q (K.chart i (g t)) = t
    rw [equiv _ ht]
    exact ext_vec ((left_append _ _).trans hl) ((right_append _ _).trans hr)
  have hrec : K.Near b (fun u => u ∈ (M.productVariety N Z Y : Set (M.Product N)) →
      K.rep u i ≠ 0 ∧ g (q (K.chart i u)) = u) := by
    have ha := (M.regular_fst N).preimage_near (y := b) A.recovers
    have hb := (M.regular_snd N).preimage_near (y := b) B.recovers
    refine (ha.and hb).mono fun u hu hm => ?_
    obtain ⟨ha, hA⟩ := hu.1 hm.1
    obtain ⟨hb, hB⟩ := hu.2 hm.2
    have hi := (M.segre_nonzero_iff N).mpr ⟨ha, hb⟩
    refine ⟨hi, ?_⟩
    rw [equiv _ hi]
    simp only [g, left_append, right_append, hA, hB]
  refine ⟨{ j := i, g := g, q := q, plot := ⟨i, hi, hF⟩, center := hg₀, lands := ?_,
            analytic := hq, origin := ?_, recovers := hrec, chart := hi, immersed := ?_ }⟩
  · exact (ht₁.eventually A.lands).and (ht₂.eventually B.lands)
  · exact (congrArg (q ∘ K.chart i) hg₀.symm).trans he.self_of_nhds
  · exact immersion_of_left_inverse hF (by rwa [Function.comp_apply, hg₀]) he

end ZilberPink.Coordinates.ProjectiveModel
