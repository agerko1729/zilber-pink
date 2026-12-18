import ZilberPink.DampedMaximum
import ZilberPink.GermAnalytic

/-!
# Perturbing an isolated fiber on a possibly singular subvariety

Use the closure of a union of regular germs approaching the
center. A polynomial vanishing on the exceptional set forces
the extremum off that set. Only the extremum needs to admit
a full-dimensional immersed plot in the closure.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Filter Set Module
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n k d : ℕ} {M : ProjectiveModel X n}
    {Y : Subvariety X} {x : X}

/-- Outside an algebraic exceptional set the closure of the
sheet contains a full-dimensional immersed plot through each
of its points near the center. -/
structure RegularSheet (M : ProjectiveModel X n) (Y : Subvariety X) (x : X) where
  S : Set M.Points
  E : Set X
  closed : IsClosed E
  avoids : ∀ u ∈ S, M.value u ∉ E
  center : M.point x ∈ closure S
  plots : M.Near x (fun y => M.point y ∈ closure S → y ∉ E →
    ∃ P : M.ImmersedPlot Y y (Order.height Y).toNat, ∀ᶠ t in 𝓝 0, M.point (P.g t) ∈ closure S)

theorem exists_chart_barrier {E : Set X} (he : IsClosed E) {j : Fin n}
    (hj : M.rep x j ≠ 0) (hx : x ∉ E) :
    ∃ g : X → ℂ, g x ≠ 0 ∧ ∀ y, M.rep y j ≠ 0 → M.GermAnalytic g y ∧ (y ∈ E → g y = 0) := by
  obtain ⟨C, hC, heq⟩ := (M.closed_iff E).mp he
  obtain ⟨A, hA⟩ := hC.1
  have hh (y : X) (hy : M.rep y j ≠ 0) : y ∈ E ↔ ∀ p ∈ A, MvPolynomial.eval (M.chart j y) p = 0 := by
    rw [heq, mem_preimage, M.cone_chart hy hC, hA]
    rfl
  have hne := mt (hh x hj).mpr hx
  push Not at hne
  obtain ⟨p, hp, hv⟩ := hne
  let g := fun v => MvPolynomial.eval v p
  have hg (v : Vec n) : AnalyticAt ℂ g v :=
    AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp analyticAt_id) p
  exact ⟨g ∘ M.chart j, hv, fun y hy =>
    ⟨(germAnalytic_chart hy).comp (hg _), fun h => (hh y hy).mp h p hp⟩⟩

variable (A : RegularSheet M Y x) {F : X → Vec k} {P : X → Prop}

/-- A local maximum with nonzero barrier, at a regular parameter.
The center of the resulting plot lies in the closure of the sheet
and can satisfy any given neighborhood condition. -/
theorem RegularSheet.exists_regular_max (L : M.LocalPlot univ x d)
    (hf : M.GermAnalytic F x) (hz : F x = 0)
    (hi : M.Near x (fun y => M.point y ∈ closure A.S → F y = 0 → y = x))
    (hn : M.Near x P) :
    ∃ (y : X) (B : M.ImmersedPlot Y y (Order.height Y).toNat) (j : Fin n) (g : X → ℂ) (ε : ℝ),
      P y ∧ M.rep y j ≠ 0 ∧ M.GermAnalytic F y ∧ M.GermAnalytic g y ∧ g y ≠ 0 ∧ 0 < ε ∧
      IsLocalMax (fun t => ‖g (B.g t)‖ *
        Real.exp (sqLength (M.chart j (B.g t)) - ε * sqLength (F (B.g t)))) 0 := by
  let j := L.j
  have hj : M.rep x j ≠ 0 := (L.recovers.self (mem_univ x)).1
  have hU := ((M.isOpen_points_iff _).mp (M.isOpen_points_chart j) x hj).and
    (hf.near.and (hi.and (hn.and A.plots)))
  have hN := (M.eventually_point_iff x (fun u => M.rep (M.value u) j ≠ 0 ∧ M.GermAnalytic F (M.value u) ∧
    (u ∈ closure A.S → F (M.value u) = 0 → M.value u = x) ∧ P (M.value u) ∧
    (u ∈ closure A.S → M.value u ∉ A.E → ∃ B : M.ImmersedPlot Y (M.value u) (Order.height Y).toNat,
      ∀ᶠ t in 𝓝 0, M.point (B.g t) ∈ closure A.S))).mpr hU
  obtain ⟨K, hxK, hK, hsub⟩ := L.compact_nhds hN
  let T := K ∩ closure A.S
  have hT : IsCompact T := hK.inter_right isClosed_closure
  let f := sqLength ∘ F ∘ M.value
  have hF : ContinuousOn f T := fun u hu =>
    (continuous_sqLength.continuousAt.comp (hsub hu.1).2.1.continuousAt).continuousWithinAt
  have hpos (u : M.Points) (hu : u ∈ T) (hne : u ≠ M.point x) : 0 < f u :=
    sqLength_pos (fun he => hne (congrArg M.point ((hsub hu.1).2.2.1 hu.2 he)))
  obtain ⟨c, hc, hgap⟩ := exists_energy_gap hT isOpen_interior (mem_interior_iff_mem_nhds.mpr hxK) hF hpos
  have hnear : ∀ᶠ u in 𝓝 (M.point x), f u < c := by
    have hfc : ContinuousAt f (M.point x) := continuous_sqLength.continuousAt.comp hf.continuousAt
    exact hfc.eventually_lt continuousAt_const (by simpa [f, hz] using hc)
  obtain ⟨u, hus, huk, huc⟩ :=
    ((mem_closure_iff_frequently.mp A.center).and_eventually (Filter.inter_mem hxK hnear)).exists
  obtain ⟨g, hg, hGa⟩ := exists_chart_barrier A.closed (hsub huk).1 (A.avoids u hus)
  let b := fun v => ‖g (M.value v)‖ * Real.exp (sqLength (M.chart j (M.value v)))
  have hb : ContinuousOn b T := by
    intro v hv
    have hvj := (hsub hv.1).1
    exact ((hGa _ hvj).1.continuousAt.norm.mul (Real.continuous_exp.continuousAt.comp
      (continuous_sqLength.continuousAt.comp (M.continuousAt_chart hvj)))).continuousWithinAt
  have hbu : 0 < b u := mul_pos (norm_pos_iff.mpr hg) (Real.exp_pos _)
  obtain ⟨ε, he, v, hv, hvK, hvb, hmax⟩ :=
    exists_damped_max hT hF hb hgap ⟨huk, subset_closure hus⟩ huc hbu
  have hgv : g (M.value v) ≠ 0 := by intro hh; simp [b, hh] at hvb
  obtain ⟨hvj, hvf, _, hvP, hvA⟩ := hsub hv.1
  obtain ⟨B, hB⟩ := hvA hv.2 (fun hy => hgv ((hGa _ hvj).2 hy))
  refine ⟨M.value v, B, j, g, ε, hvP, hvj, hvf, (hGa _ hvj).1, hgv, he, ?_⟩
  have hBt : Tendsto (M.point ∘ B.g) (𝓝 0) (𝓝 v) := by
    simpa only [Function.comp_apply, B.center, point_value] using B.plot.continuousAt_point.tendsto
  filter_upwards [hB, hBt.eventually (mem_interior_iff_mem_nhds.mp hvK)] with t ht hk
  have hh := hmax (show M.point (B.g t) ∈ T from ⟨hk, ht⟩)
  simpa only [f, b, Function.comp_apply, value_point, B.center, mul_assoc, ← Real.exp_add, neg_mul,
    sub_eq_add_neg] using hh

end ZilberPink.Coordinates.ProjectiveModel
