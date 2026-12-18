import ZilberPink.PeriodRank
import ZilberPink.ProjectedDimension

/-!
# Period dimension is bounded by source dimension on a smooth base

The local section in the smoothness hypothesis lifts to a plot. Every
plot at its center factors, as a germ, through that plot by projection
in affine coordinates. In a frame pulled back along the projection,
the chain rule shows that the period derivative kills every vector
killed by the affine chart derivative. This persists in any frame.
A successful period test thus gives a holomorphic immersion, bounding
the test by the height of any subvariety containing the germ.
-/

namespace ZilberPink.Coordinates

open Filter
open scoped Topology

variable {X : Type*} [TopologicalSpace X] {n d k r : ℕ} {M : ProjectiveModel X n}
  {f : Vec k → X}

namespace ProjectiveModel

/-- A plot is holomorphic in every standard affine chart containing its center. -/
theorem Plot.analytic_chart (hf : M.Plot f) {j : Fin n} (hj : M.rep (f 0) j ≠ 0) :
    AnalyticAt ℂ (M.chart j ∘ f) 0 := by
  obtain ⟨l, hl, ha⟩ := hf
  let g := M.chart l ∘ f
  have h (i : Fin n) : AnalyticAt ℂ (fun t => g t i) 0 := analyticAt_pi_iff.mp ha i
  have hq : AnalyticAt ℂ (fun t i => g t i / g t j) 0 :=
    analyticAt_pi_iff.mpr fun i => (h i).div (h j) (div_ne_zero hj hl.self_of_nhds)
  apply hq.congr
  filter_upwards [hl] with t ht
  funext i
  exact div_div_div_cancel_right₀ ht _ _

private theorem eq_of_chart_eq {j : Fin n} {x y : X}
    (hx : M.rep x j ≠ 0) (hy : M.rep y j ≠ 0) (h : M.chart j x = M.chart j y) : x = y := by
  apply M.injective x y _ (div_ne_zero hx hy)
  funext i
  change M.rep x i = (M.rep x j / M.rep y j) * M.rep y i
  rw [div_mul_eq_mul_div, eq_div_iff hy, mul_comm (M.rep x j)]
  exact (div_eq_div_iff hx hy).mp (congrFun h i)

/-- A centered plot in a subset and an analytic map recovering a
parameter for each nearby point of the subset. -/
structure LocalPlot (M : ProjectiveModel X n) (S : Set X) (x : X) (d : ℕ) where
  /-- Denominator of the affine chart. -/
  j : Fin n
  /-- Local parametrization at the origin. -/
  g : Vec d → X
  /-- Parameters read off in affine coordinates. -/
  q : Vec n → Vec d
  plot : M.Plot g
  center : g 0 = x
  lands : ∀ᶠ t in 𝓝 (0 : Vec d), g t ∈ S
  analytic : AnalyticAt ℂ q (M.chart j x)
  origin : q (M.chart j x) = 0
  recovers : M.Near x (fun y => y ∈ S → M.rep y j ≠ 0 ∧ g (q (M.chart j y)) = y)

variable {S : Set X} {x : X}

/-- A smooth inverse chart on a subset gives a local parametrization.
The section is lifted by uniqueness of points in the affine chart. -/
theorem localPlot_of_section (hx : x ∈ S) {j : Fin n} (idx : Fin d → Fin n)
    (s : Vec d → Vec n) (ha : AnalyticAt ℂ s (M.chart j x ∘ idx))
    (he : ∀ᶠ t in 𝓝 (M.chart j x ∘ idx), ∃ y ∈ S, M.rep y j ≠ 0 ∧ M.chart j y = s t)
    (hn : M.Near x (fun y => y ∈ S → M.rep y j ≠ 0 ∧ s (M.chart j y ∘ idx) = M.chart j y)) :
    Nonempty (M.LocalPlot S x d) := by
  classical
  obtain ⟨l, hl, U, hU, hnear⟩ := hn
  let u := M.chart j x ∘ idx
  let q := fun v : Vec n => v ∘ idx - u
  have hpr : AnalyticAt ℂ (fun v : Vec n => v ∘ idx) (M.chart j x) :=
    analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mp analyticAt_id (idx i)
  have hq : AnalyticAt ℂ q (M.chart j x) := hpr.sub analyticAt_const
  have hq0 : q (M.chart j x) = 0 := sub_self _
  let P := fun t y => y ∈ S ∧ M.rep y j ≠ 0 ∧ M.chart j y = s (t + u)
  let g := fun t => if h : ∃ y, P t y then h.choose else x
  have hg (t) (h : ∃ y, P t y) : P t (g t) := by
    simpa only [g, dif_pos h] using h.choose_spec
  have hrec (y : X) (hy : M.rep y l ≠ 0) (hyU : M.chart l y ∈ U) (hyS : y ∈ S) :
      M.rep y j ≠ 0 ∧ g (q (M.chart j y)) = y := by
    obtain ⟨hyj, hsy⟩ := hnear y hy hyU hyS
    have hPy : P (q (M.chart j y)) y := by
      refine ⟨hyS, hyj, ?_⟩
      simpa only [q, sub_add_cancel] using hsy.symm
    have hgy := (hg _ ⟨y, hPy⟩).2
    exact ⟨hyj, eq_of_chart_eq hgy.1 hyj (hgy.2.trans hPy.2.2.symm)⟩
  have hg0 : g 0 = x := hq0 ▸ (hrec x hl (mem_of_mem_nhds hU) hx).2
  have ht : AnalyticAt ℂ (fun t : Vec d => t + u) 0 := analyticAt_id.add analyticAt_const
  have htu : Tendsto (fun t : Vec d => t + u) (𝓝 0) (𝓝 u) := by
    simpa only [zero_add] using ht.continuousAt.tendsto
  have hgP : ∀ᶠ t in 𝓝 (0 : Vec d), P t (g t) := (htu.eventually he).mono hg
  have hplot : M.Plot g :=
    ⟨j, hgP.mono (fun _ h => h.2.1),
      (ha.comp_of_eq ht (zero_add u)).congr (hgP.mono fun _ h => h.2.2.symm)⟩
  exact ⟨j, g, q, hplot, hg0, hgP.mono (fun _ h => h.1), hq, hq0, l, hl, U, hU, hrec⟩

theorem SmoothOfDim.exists_local_plot (hs : M.SmoothOfDim d) (x : X) :
    Nonempty (M.LocalPlot Set.univ x d) := by
  obtain ⟨j, _, idx, s, ha, he, l, hl, U, hU, hn⟩ := hs x
  refine localPlot_of_section (Set.mem_univ x) idx s ha ?_
    ⟨l, hl, U, hU, fun y hy h _ => hn y hy h⟩
  filter_upwards [he] with t ht
  obtain ⟨y, hj, hy⟩ := ht.2
  exact ⟨y, Set.mem_univ _, hj, hy⟩

/-- The affine chart of a local parametrization works for every plot
in the subset through the center. -/
theorem LocalPlot.factor (P : M.LocalPlot S (f 0) d) (hf : M.Plot f)
    (hS : ∀ᶠ t in 𝓝 (0 : Vec k), f t ∈ S) :
    (∀ᶠ t in 𝓝 (0 : Vec k), M.rep (f t) P.j ≠ 0) ∧ AnalyticAt ℂ (M.chart P.j ∘ f) 0 ∧
      f =ᶠ[𝓝 0] P.g ∘ P.q ∘ M.chart P.j ∘ f := by
  have hr := ((hf.eventually_of_near P.recovers).and hS).mono fun _ h => h.1 h.2
  have hj := hr.mono fun _ h => h.1
  exact ⟨hj, hf.analytic_chart hj.self_of_nhds, hr.mono fun _ h => h.2.symm⟩

end ProjectiveModel

namespace Variation

variable (V : Variation M r) {i : X} {A : Vec d → Mat r} {B : Vec k → Mat r}
  {g : Vec d → X} {q : Vec k → Vec d}

/-- Chain rule for the kernel of the period derivative. The two
frames can be chosen independently in the same marking. -/
theorem flagKernel_of_factorization (hq : AnalyticAt ℂ q 0) (h0 : q 0 = 0)
    (he : f =ᶠ[𝓝 0] g ∘ q) (ha : HorizontalFrame V.label (V.H i ∘ g) A)
    (hb : HorizontalFrame V.label (V.H i ∘ f) B) :
    flagKernel V.label B = (fderiv ℂ q 0) ⁻¹' flagKernel V.label A := by
  have hC (u l) : AnalyticAt ℂ (fun t => (A ∘ q) t u l) 0 :=
    (ha.analytic u l).comp_of_eq hq h0
  have ht : Tendsto q (𝓝 0) (𝓝 0) := by simpa only [h0] using hq.continuousAt.tendsto
  have hflags := ht.eventually ha.flags
  have hBC : flagKernel V.label B = flagKernel V.label (A ∘ q) := by
    apply flagKernel_eq hb.analytic hb.flags.self_of_nhds.1 hC hflags.self_of_nhds.1
    filter_upwards [he, hflags, hb.flags] with t het hat hbt
    intro p
    calc
      step V.label (B t) p = step V.label (V.H i (f t)) p := hbt.2 p
      _ = step V.label (A (q t)) p := by
        rw [het]
        exact (hat.2 p).symm
  rw [hBC]
  ext v
  have hd : tangent (A ∘ q) v = tangent A (fderiv ℂ q 0 v) := by
    ext u l
    change fderiv ℂ ((fun t => A t u l) ∘ q) 0 v = _
    have h : DifferentiableAt ℂ (fun t => A t u l) (q 0) := by
      rw [h0]
      exact (ha.analytic u l).differentiableAt
    rw [fderiv_comp 0 h hq.differentiableAt, ContinuousLinearMap.comp_apply, h0]
    rfl
  simp only [flagKernel, Set.mem_preimage, Set.mem_setOf_eq, hd, Function.comp_apply, h0]

/-- Pullback along a germ of a holomorphic map cannot increase flag rank. -/
theorem flagRank_le_of_factorization (hq : AnalyticAt ℂ q 0) (h0 : q 0 = 0)
    (he : f =ᶠ[𝓝 0] g ∘ q) (ha : HorizontalFrame V.label (V.H i ∘ g) A)
    (hb : HorizontalFrame V.label (V.H i ∘ f) B) :
    flagRank V.label B ≤ flagRank V.label A := by
  let D := (flagDerivative V.label A).comp (fderiv ℂ q 0).toLinearMap
  have hk : (flagDerivative V.label B).ker = D.ker := by
    ext v
    change flagDerivative V.label B v = 0 ↔ flagDerivative V.label A (fderiv ℂ q 0 v) = 0
    rw [flagDerivative_eq_zero_iff hb.flags.self_of_nhds.1,
      flagDerivative_eq_zero_iff ha.flags.self_of_nhds.1,
      V.flagKernel_of_factorization hq h0 he ha hb, Set.mem_preimage]
  have hd := (flagDerivative V.label B).finrank_range_add_finrank_ker
  rw [hk] at hd
  calc
    flagRank V.label B = Module.finrank ℂ D.range :=
      Nat.add_right_cancel (hd.trans D.finrank_range_add_finrank_ker.symm)
    _ ≤ flagRank V.label A := Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)

/-- A local parametrization realizes the largest flag rank among plots
through its center, even with different markings on the two plots. -/
theorem flagRank_le_local {S : Set X} (P : M.LocalPlot S (f 0) d) (hf : M.Plot f)
    (hS : ∀ᶠ t in 𝓝 (0 : Vec k), f t ∈ S) {l : X} (hi : f 0 ∈ V.patch i) (hl : f 0 ∈ V.patch l)
    (ha : HorizontalFrame V.label (V.H i ∘ P.g) A) (hb : HorizontalFrame V.label (V.H l ∘ f) B) :
    flagRank V.label B ≤ flagRank V.label A := by
  obtain ⟨_, hc, he⟩ := P.factor hf hS
  obtain ⟨C, hC⟩ := V.transversality i k f hf (hf.eventually_of_near (V.openPatch i _ hi))
  rw [flagRank_eq_of_flagKernel_eq hb.flags.self_of_nhds.1 hC.flags.self_of_nhds.1
    (V.chart_flagKernel hf hi hl hb hC)]
  exact V.flagRank_le_of_factorization (P.analytic.comp_of_eq hc rfl) P.origin he ha hC

/-- On a smooth base, a plot with injective flag derivative is immersed
in affine coordinates. No smoothness is required of a subvariety
containing the plot. -/
theorem immersed_of_flagKernel (hs : M.SmoothOfDim d) (hf : M.Plot f) (hi : f 0 ∈ V.patch i)
    (hb : HorizontalFrame V.label (V.H i ∘ f) B) (hk : flagKernel V.label B ⊆ {0}) :
    ∃ j, (∀ᶠ t in 𝓝 (0 : Vec k), M.rep (f t) j ≠ 0) ∧
      AnalyticAt ℂ (M.chart j ∘ f) 0 ∧ Function.Injective (fderiv ℂ (M.chart j ∘ f) 0) := by
  obtain ⟨P⟩ := hs.exists_local_plot (f 0)
  obtain ⟨hj, hc, he⟩ := P.factor hf (Eventually.of_forall fun _ => Set.mem_univ _)
  refine ⟨P.j, hj, hc, ?_⟩
  have hgi : P.g 0 ∈ V.patch i := P.center.symm ▸ hi
  obtain ⟨A, hA⟩ := V.transversality i d P.g P.plot
    (P.plot.eventually_of_near (V.openPatch i _ hgi))
  let F := M.chart P.j ∘ f
  have hq : AnalyticAt ℂ P.q (F 0) := P.analytic
  rw [V.flagKernel_of_factorization (hq.comp hc) P.origin he hA hb] at hk
  have hker (v : Vec k) (hv : fderiv ℂ F 0 v = 0) : v = 0 := by
    apply hk
    change fderiv ℂ (P.q ∘ F) 0 v ∈ flagKernel V.label A
    rw [fderiv_comp 0 hq.differentiableAt hc.differentiableAt, ContinuousLinearMap.comp_apply,
      hv, map_zero]
    exact (flagDerivative_eq_zero_iff hA.flags.self_of_nhds.1 _).mp (map_zero _)
  intro v w hvw
  exact sub_eq_zero.mp (hker (v - w) (by rw [map_sub, hvw, sub_self]))

variable [IrreducibleSpace X]

theorem periodTest_le_source (hs : M.Smooth) (Z : Subvariety X)
    (hk : V.periodTest (Z : Set X) k) : (k : ℤ) ≤ sdim Z := by
  obtain ⟨i, f, B, hf, hz, hb, hker⟩ := hk
  obtain ⟨j, hj, ha, hi⟩ := V.immersed_of_flagKernel hs.2 hf hz.self_of_nhds.1 hb hker
  exact M.immersion_dim_le hs.1 (hz.mono fun _ h => h.2) hj ha hi

/-- The bound holds for every subvariety, including singular ones. -/
theorem period_le_source (hs : M.Smooth) (Z : Subvariety X) : V.data.p Z ≤ sdim Z := by
  classical
  apply V.periodTest_le_source hs Z
  exact Nat.findGreatest_spec (Nat.zero_le _) (V.periodTest_zero Z.isIrreducible.1)

end Variation
end ZilberPink.Coordinates
