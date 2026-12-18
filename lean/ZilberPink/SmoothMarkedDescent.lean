import ZilberPink.RegularMaxima
import ZilberPink.SmoothImmersion

/-!
# Marked descent on a smooth base

A sheet of regular points accumulates at the prescribed center.
Inside that sheet maximal groups recur arbitrarily near the
center in the same marking. The arithmetic descent therefore
needs no cover of the singular points of the envelope.
-/

namespace ZilberPink.Coordinates

open Filter Set Module
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n d r : ℕ}
    {M : ProjectiveModel X n}

namespace ProjectiveModel

/-- The dimension of a smooth parametrization is the algebraic
dimension of the model. -/
theorem SmoothOfDim.eq_height (hs : M.SmoothOfDim d) : d = (Order.height (whole X)).toNat := by
  obtain ⟨x, _, ⟨B⟩⟩ := M.exists_immersedPlot (whole X)
  obtain ⟨P⟩ := hs.immersedPlot x
  have hle := M.immersion_dim_le (M.height_lt_top (whole X)) P.lands P.chart
    (P.plot.analytic_chart P.chart.self_of_nhds) P.immersed
  change (d : ℤ) ≤ (Order.height (whole X)).toNat at hle
  let F := M.chart B.j ∘ P.g
  let Q := P.q ∘ M.chart P.j ∘ B.g
  have hQ₀ : Q 0 = 0 := by simp only [Q, Function.comp_apply, B.center, P.origin]
  have hB : M.rep (B.g 0) P.j ≠ 0 := by simpa only [P.center, B.center] using P.chart.self_of_nhds
  have hP : M.rep (P.g 0) B.j ≠ 0 := by simpa only [P.center, B.center] using B.chart.self_of_nhds
  have hq : AnalyticAt ℂ Q 0 :=
    P.analytic.comp_of_eq (B.plot.analytic_chart hB) (congrArg (M.chart P.j) B.center)
  have hf : AnalyticAt ℂ F (Q 0) := by rw [hQ₀]; exact P.plot.analytic_chart hP
  have hr : M.Near (B.g 0) (fun y => P.g (P.q (M.chart P.j y)) = y) := by
    rw [B.center]
    exact P.recovers.mono fun y hy => (hy (mem_univ y)).2
  have he : M.chart B.j ∘ B.g =ᶠ[𝓝 0] F ∘ Q := by
    filter_upwards [B.plot.eventually_of_near hr] with t ht
    exact congrArg (M.chart B.j) ht.symm
  have hi : Function.Injective (fderiv ℂ Q 0).toLinearMap := by
    intro a b hab
    apply B.immersed
    rw [he.fderiv_eq, fderiv_comp 0 hf.differentiableAt hq.differentiableAt]
    exact congrArg (fderiv ℂ F (Q 0)) hab
  have hge := LinearMap.finrank_le_finrank_of_injective hi
  simp only [Vec, finrank_pi, Fintype.card_fin] at hge
  omega

theorem SmoothOfDim.smooth (hs : M.SmoothOfDim d) : M.Smooth :=
  ⟨M.height_lt_top (whole X), hs.eq_height ▸ hs⟩

end ProjectiveModel

namespace Variation

variable (V : Variation M r) {L : Subvariety X} {x i : X} {j : Fin n}

/-- A nearby maximal group contains the group at the center and
realizes the generic orbit dimension there. -/
theorem exists_max_group_near_smooth (hs : M.Smooth)
    (hx : x ∈ (L : Set X)) (hi : x ∈ V.patch i) {P : X → Prop} (hp : M.Near x P) :
    ∃ y ∈ (L : Set X), ∃ hy : y ∈ V.patch i, P y ∧ V.markedGroup i x ⊆ V.markedGroup i y ∧
      V.dimPointLie y = V.data.g L ∧ V.pointOrbitRank y = V.data.a L ∧
      Filtered.rank (parabolicSpace V.label (V.H i x)) (V.chartLieSpace hy) = V.data.a L := by
  obtain ⟨E, hE, hn, hreg⟩ := M.generic_immersedPlot L
  obtain ⟨y, _, hy, hym, _, _, hxy, hr, hcl⟩ := V.regular_control_max hs hx hi hE hn hreg
  have hnear := (M.eventually_point_iff x (fun w => M.Near (M.value w) P)).mpr hp.near
  obtain ⟨w, hw, hwp⟩ := ((mem_closure_iff_frequently.mp hcl).and_eventually hnear).exists
  obtain ⟨z, hzL, ⟨hzp, hzz⟩, hzm, hza⟩ := V.exists_maxima_near hs hw.1 (hwp.and hw.2.2)
  obtain ⟨hz, hzy⟩ := hzz hzL
  have he : V.chartLieSpace hz = V.chartLieSpace hy :=
    Submodule.eq_of_le_of_finrank_eq (lieSpace_mono _ _ hzy)
      ((V.chart_finrank hz).symm.trans (hzm.trans (hym.symm.trans (V.chart_finrank hy))))
  have hyz := (V.markedGroup_rational hz).pointGroup_subset_of_lie (V.polarized i y hy).basis he.ge
  exact ⟨z, hzL, hz, hzp, hxy.trans hyz, hzm, hza, he.symm ▸ hr⟩

variable {I : Type*} {l : Filter I} {t : I → X} {G : Set (Mat r)}

theorem marked_descent_smooth [l.NeBot] (hs : M.Smooth) (hM : M.StableOverAlgebraics)
    (hi : x ∈ V.patch i) (hb : ∀ m k K, (V.tensorVariation m k).BoundedSheetAlternative L i x K)
    (he : M.arithmeticClosure {x} = (L : Set X)) (hxj : M.rep x j ≠ 0)
    (hj : ∀ᶠ s in l, M.rep (t s) j ≠ 0) (ht : Tendsto (M.chart j ∘ t) l (𝓝 (M.chart j x)))
    (hq : ∀ᶠ s in l, M.AlgebraicPoint (t s)) (hG : RationalGroup G)
    (hg : ∀ᶠ s in l, t s ∈ (L : Set X) ∧ t s ∈ V.patch i ∧ V.markedGroup i (t s) ⊆ G) :
    ∃ y ∈ (L : Set X), ∃ hy : y ∈ V.patch i,
      V.markedGroup i x ⊆ V.markedGroup i y ∧ V.markedGroup i y ⊆ G ∧
      V.dimPointLie y = V.data.g L ∧ V.pointOrbitRank y = V.data.a L ∧
      Filtered.rank (parabolicSpace V.label (V.H i x)) (V.chartLieSpace hy) = V.data.a L := by
  have hx : x ∈ (L : Set X) := he ▸ M.subset_arithmeticClosure {x} (mem_singleton x)
  have hp := V.near_markedGroup_of_limit hM hb he hxj hj ht hq hG hg
  obtain ⟨y, hyL, hy, hm, hxy, hr⟩ := V.exists_max_group_near_smooth hs hx hi hp
  exact ⟨y, hyL, hy, hxy, hm hyL hy, hr⟩

end Variation
end ZilberPink.Coordinates
