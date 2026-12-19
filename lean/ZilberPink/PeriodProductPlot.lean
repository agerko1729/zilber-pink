import ZilberPink.SPProductPlot
import ZilberPink.ExactCover

/-!
# Combining crossing charts on a Segre product
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Function Set Filter
open scoped Topology
noncomputable section

open HodgeSum Segre
variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T] {n m d e : ℕ}
    {M : ProjectiveModel X n} {N : ProjectiveModel T m} {x : X} {y : T}

theorem LocalPlot.full_product (A : M.LocalPlot univ x d) (B : N.LocalPlot univ y e) :
    ∃ C : (M.segre N).LocalPlot univ ⟨x,y⟩ (d+e),
      C.g = fun t => ⟨A.g (left t),B.g (right t)⟩ := by
  have ha' : ∀ᶠ t in 𝓝 0, M.rep (A.g t) A.j ≠ 0 := by
    refine A.plot.eventually_of_near (show M.Near (A.g 0) (fun v => M.rep v A.j ≠ 0) from ?_)
    rw [A.center]
    exact A.recovers.mono fun _ h => (h (mem_univ _)).1
  have hb' : ∀ᶠ t in 𝓝 0, N.rep (B.g t) B.j ≠ 0 := by
    refine B.plot.eventually_of_near (show N.Near (B.g 0) (fun v => N.rep v B.j ≠ 0) from ?_)
    rw [B.center]
    exact B.recovers.mono fun _ h => (h (mem_univ _)).1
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
    filter_upwards [ht₁.eventually ha', ht₂.eventually hb'] with t hu hv
    exact (M.segre_nonzero_iff N).mpr ⟨hu, hv⟩
  have hF : AnalyticAt ℂ (K.chart i ∘ g) 0 := by
    have ha := (A.plot.analytic_chart ha'.self_of_nhds).comp_of_eq h₁ rfl
    have hb := (B.plot.analytic_chart hb'.self_of_nhds).comp_of_eq h₂ rfl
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
  have hrec : K.Near b (fun u => u ∈ univ →
      K.rep u i ≠ 0 ∧ g (q (K.chart i u)) = u) := by
    have ha := (M.regular_fst N).preimage_near (y := b) A.recovers
    have hb := (M.regular_snd N).preimage_near (y := b) B.recovers
    refine (ha.and hb).mono fun u hu _ => ?_
    obtain ⟨ha, hA⟩ := hu.1 (mem_univ _)
    obtain ⟨hb, hB⟩ := hu.2 (mem_univ _)
    have hi := (M.segre_nonzero_iff N).mpr ⟨ha, hb⟩
    refine ⟨hi, ?_⟩
    rw [equiv _ hi]
    simp only [g, left_append, right_append, hA, hB]
  refine ⟨{ j := i, g := g, q := q, plot := ⟨i,hi,hF⟩, center := hg₀, lands := .of_forall fun _ => mem_univ _,
            analytic := hq, origin := ?_, recovers := hrec },rfl⟩
  rw [equiv b H,A.origin,B.origin]
  exact ext_vec (left_append ..) (right_append ..)
end
end ZilberPink.Coordinates.ProjectiveModel
