import ZilberPink.FAArc
import ZilberPink.FASection
import ZilberPink.HorizontalRank
import ZilberPink.CompactCurve

/-!
# Maximum principle on a smooth base

At a local maximum of the signed polarized energy of a
filtration projection of a fixed vector, that projection
is constant in a neighborhood.
-/

namespace ZilberPink.Coordinates.FixedPart

open Set Metric Matrix Filter SplitAnalytic FiniteMonodromy
open scoped Topology Matrix.Norms.Elementwise

variable {r d : ℕ} {w p : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {F H : Vec d → Mat r}

private theorem const_of_lines {f : Vec d → Vec r} (hf : AnalyticAt ℂ f 0)
    (he : ∀ v : Vec d, ∀ᶠ z : ℂ in 𝓝 0, f (z • v) = f 0) : ∀ᶠ t in 𝓝 0, f t = f 0 := by
  obtain ⟨ε, hε, hu⟩ := Metric.mem_nhds_iff.mp hf.eventually_analyticAt
  filter_upwards [ball_mem_nhds _ hε] with v hv
  let g := fun z : ℂ => f (z • v)
  have hg : AnalyticOnNhd ℂ g (closedBall 0 1) := by
    intro z hz
    have h : ‖z‖ ≤ 1 := by simpa using hz
    have hi : z • v ∈ ball 0 ε := by
      simp only [mem_ball, dist_zero_right, norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg v) h).trans_lt (by simpa using hv)
    exact (hu hi).comp_of_eq (analyticAt_id.smul analyticAt_const) rfl
  have h : g 1 = f 0 := hg.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    (convex_closedBall 0 1).isPreconnected (by simp) (he v) (by simp)
  simpa only [g, one_smul] using h

theorem projection_stationary (h : HorizontalFrame a H F) (h₀ : F 0 = H 0)
    (ht : ∀ᶠ t in 𝓝 0, HorizontalFrame a (fun u => H (t + u)) (fun u => F (t + u)))
    (hb : ∀ᶠ t in 𝓝 0, Polarized w a Q (H t)) (v : Vec r)
    (hm : ∀ᶠ t in 𝓝 0, energy w p Q ((projector a (H t) p).mulVec v) ≤
      energy w p Q ((projector a (H 0) p).mulVec v)) :
    ∀ᶠ t in 𝓝 0, (projector a (H t) p).mulVec v = (projector a (H 0) p).mulVec v := by
  obtain ⟨f, hf, hf₀, hu, hdf⟩ := exists_section h h₀ ht (projection_mem a (H 0) p v)
  obtain ⟨k, hk, hk₀, hv, hdk⟩ := exists_section h h₀ ht (projection_mem a (H 0) (w + 1 - p) (star v))
  have hF : AnalyticAt ℂ F 0 := analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr (h.analytic i)
  have ha (b : Vec d) : ∀ᶠ z : ℂ in 𝓝 0, f (z • b) = f 0 ∧ k (z • b) = k 0 := by
    let l := fun z : ℂ => z • b
    have hl : AnalyticAt ℂ l 0 := analyticAt_id.smul analyticAt_const
    have hl₀ : l 0 = 0 := zero_smul _ _
    have ht' : Tendsto l (𝓝 0) (𝓝 0) := by simpa only [hl₀] using hl.continuousAt.tendsto
    have he : ∀ᶠ z in 𝓝 0, (f ∘ l) z = (f ∘ l) 0 ∧ (k ∘ l) z = (k ∘ l) 0 := by
      refine arc_constant (H := H ∘ l) (p := p) (hF.comp_of_eq hl hl₀).continuousAt ?_
        (ht'.eventually h.flags) (ht'.eventually hb) v
        (hf.comp_of_eq hl hl₀) (hk.comp_of_eq hl hl₀) ?_ ?_ ?_ ?_ (hdf b) (hdk b) ?_
      · simpa only [Function.comp_apply, hl₀] using h₀
      · simpa only [Function.comp_apply, hl₀] using hf₀
      · simpa only [Function.comp_apply, hl₀] using hk₀
      · simp only [Function.comp_apply, hl₀]
        exact ht'.eventually hu
      · simp only [Function.comp_apply, hl₀]
        exact ht'.eventually hv
      simp only [Function.comp_apply, hl₀, hf₀]
      exact ht'.eventually hm
    simpa only [Function.comp_apply, hl₀] using he
  have hd := const_of_lines hf (fun b => (ha b).mono fun _ h => h.1)
  have he := const_of_lines hk (fun b => (ha b).mono fun _ h => h.2)
  filter_upwards [hb, hu, hv, hd, he] with t hh hu hv hd he
  have hv' : v = f t + star (k t) := by
    rw [hd, he, hf₀, hk₀, projection_complement hb.self_of_nhds]
  rw [← hf₀, hv', mulVec_add, projector_fixes a _ hh.basis _ hu.1, projector_kills a _ hh _ hv.1,
    add_zero, hd]

end ZilberPink.Coordinates.FixedPart

namespace ZilberPink.Coordinates.Variation

open Filter SplitAnalytic FiniteMonodromy FixedPart
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {x : X} {p : ℤ}

theorem near_stationary_projection (hs : M.Smooth) (v : Vec r)
    (hm : M.Near x fun y => energy V.weight p (V.Q x) ((projector V.label (V.H x y) p).mulVec v) ≤
      energy V.weight p (V.Q x) ((projector V.label (V.H x x) p).mulVec v)) :
    M.Near x fun y => (projector V.label (V.H x y) p).mulVec v =
      (projector V.label (V.H x x) p).mulVec v := by
  obtain ⟨P⟩ := hs.2.exists_local_plot x
  have hi : P.g 0 ∈ V.patch x := P.center.symm ▸ V.covers x
  have hp := P.plot.eventually_of_near (V.openPatch _ _ hi)
  obtain ⟨F, hF⟩ := V.transversality x _ P.g P.plot hp
  obtain ⟨G, h₀, hG, _⟩ := hF.normalized (V.polarized _ _ hi).basis
  have hh := hp.mono fun t h => V.polarized x (P.g t) h
  have hk := P.plot.eventually_of_near (P.center.symm ▸ hm)
  have hm' : ∀ᶠ t in 𝓝 0, energy V.weight p (V.Q x) ((projector V.label (V.H x (P.g t)) p).mulVec v) ≤
      energy V.weight p (V.Q x) ((projector V.label (V.H x (P.g 0)) p).mulVec v) := by
    simpa only [P.center] using hk
  have he := projection_stationary hG h₀ (V.eventually_horizontalFrame P.plot hi hG) hh v hm'
  apply P.near_of_eventually
  simpa only [Function.comp_apply, P.center] using he

end ZilberPink.Coordinates.Variation
