import ZilberPink.AnalyticCover
import ZilberPink.PeriodRank
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Constancy of the Hodge filtration at period rank zero

The real differential of a Hodge projector kills the upper filtration
step and the conjugate of its opposite step. These spaces together
contain every column of the splitting frame.
-/

namespace ZilberPink.FlatFlag

open ZilberPink.Coordinates ZilberPink.SplitAnalytic Filter Matrix
open scoped Topology

variable {r d : ℕ} {a : Fin r → ℤ}

private noncomputable def dM (A : Vec d → Mat r) (v : Vec d) : Mat r :=
  fun i j => fderiv ℝ (fun t => A t i j) 0 v

private noncomputable def dV (f : Vec d → Vec r) (v : Vec d) : Vec r :=
  fun i => fderiv ℝ (fun t => f t i) 0 v

private theorem dV_mulVec {A : Vec d → Mat r} {f : Vec d → Vec r}
    (ha : AnalyticMatrix A 0) (hf : ∀ i, AnalyticAt ℝ (fun t => f t i) 0) (v : Vec d) :
    dV (fun t => (A t).mulVec (f t)) v = (A 0).mulVec (dV f v) + (dM A v).mulVec (f 0) := by
  funext i
  simp only [dV, dM, Pi.add_apply, mulVec, dotProduct, ← Finset.sum_add_distrib]
  rw [fderiv_fun_sum (fun j _ => ((ha i j).fun_mul (hf j)).differentiableAt),
    ContinuousLinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [fderiv_fun_mul (ha i j).differentiableAt (hf j).differentiableAt]
  simp [mul_comm]

private theorem dV_star (f : Vec d → Vec r) (v : Vec d) :
    dV (fun t => star (f t)) v = star (dV f v) := by
  funext i
  change fderiv ℝ (fun t => star (f t i)) 0 v = _
  rw [fderiv_star]
  rfl

/-- If a moving vector and its derivative belong to the same
eigenspace, the derivative of the operator kills the vector. -/
private theorem kills {P : Vec d → Mat r} {f : Vec d → Vec r} {c : ℂ} {v : Vec d}
    (hp : AnalyticMatrix P 0) (hf : ∀ i, AnalyticAt ℝ (fun t => f t i) 0)
    (he : ∀ᶠ t in 𝓝 (0 : Vec d), (P t).mulVec (f t) = c • f t)
    (hd : (P 0).mulVec (dV f v) = c • dV f v) :
    (dM P v).mulVec (f 0) = 0 := by
  have h : dV (fun t => (P t).mulVec (f t)) v = c • dV f v := by
    funext i
    have hi : (fun t => (P t).mulVec (f t) i) =ᶠ[𝓝 (0 : Vec d)] (fun t => c * f t i) :=
      he.mono (fun _ ht => congrFun ht i)
    unfold dV
    rw [hi.fderiv_eq, fderiv_const_mul (hf i).differentiableAt]
    rfl
  rw [dV_mulVec hp hf, hd] at h
  exact add_eq_left.mp h

private theorem step_anti (B : Mat r) : Antitone (step a B) := by
  rintro p q hpq _ ⟨u, hu, rfl⟩
  exact ⟨u, fun i hi => hu i (fun h => hi (hpq.trans h)), rfl⟩

variable {B H : Vec d → Mat r}

/-- A filtered linear combination of frame columns differentiates
inside the same step when the flag derivative vanishes. -/
private theorem dV_mem_step (hb : HorizontalFrame a H B) {v : Vec d}
    (hv : v ∈ flagKernel a B) {p : ℤ} {u : Vec r} (hu : ∀ j, ¬ p ≤ a j → u j = 0) :
    dV (fun t => (B t).mulVec u) v ∈ step a (H 0) p := by
  have ha : AnalyticMatrix B 0 := fun i j => (hb.analytic i j).restrictScalars
  have he : dM B v = tangent B v := by
    ext i j
    unfold dM tangent
    rw [(hb.analytic i j).differentiableAt.fderiv_restrictScalars ℝ]
    rfl
  have hz : dV (fun _ : Vec d => u) v = 0 := by ext i; simp [dV]
  rw [dV_mulVec (f := fun _ => u) ha (fun _ => analyticAt_const), he, hz, mulVec_zero, zero_add,
    ← hb.flags.self_of_nhds.2]
  have hs : (tangent B v).mulVec u = ∑ j, u j • (tangent B v).col j := by
    ext i
    simp [mulVec, dotProduct, col, mul_comm]
  rw [hs]
  apply (stepSpace a (B 0) p).sum_mem
  intro j _
  by_cases hj : p ≤ a j
  · exact (stepSpace a (B 0) p).smul_mem _ (step_anti (B 0) hj (hv j))
  · rw [hu j hj, zero_smul]
    exact (stepSpace a (B 0) p).zero_mem

variable {w : ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

/-- The real derivative kills both parts of the splitting, since the
kernel condition also controls the derivatives of conjugate columns. -/
private theorem dM_projector (hb : HorizontalFrame a H B)
    (hpol : ∀ᶠ t in 𝓝 (0 : Vec d), Polarized w a Q (H t))
    {v : Vec d} (hv : v ∈ flagKernel a B) (p : ℤ) :
    dM (fun t => projector a (H t) p) v = 0 := by
  let P := fun t => projector a (H t) p
  have hf := hb.flags.mono (fun _ ht => ht.2)
  have h₀ := hpol.self_of_nhds
  have ha : AnalyticMatrix B 0 := fun i j => (hb.analytic i j).restrictScalars
  have hp : AnalyticMatrix P 0 :=
    analytic_projector a ha hb.flags.self_of_nhds.1 hf hpol p
  have upper (x : Vec r) (hx : x ∈ step a (H 0) p) : (dM P v).mulVec x = 0 := by
    rw [← hf.self_of_nhds] at hx
    obtain ⟨u, hu, rfl⟩ := hx
    apply kills (f := fun t => (B t).mulVec u) (c := 1) hp (ha.mulVec u)
    · filter_upwards [hf, hpol] with t hft ht
      rw [one_smul]
      apply projector_fixes a (H t) ht.basis
      rw [← hft]
      exact ⟨u, hu, rfl⟩
    · rw [one_smul]
      exact projector_fixes a (H 0) h₀.basis p (dV_mem_step hb hv hu)
  have lower (x : Vec r) (hx : x ∈ step a (H 0) (w + 1 - p)) :
      (dM P v).mulVec (star x) = 0 := by
    rw [← hf.self_of_nhds] at hx
    obtain ⟨u, hu, rfl⟩ := hx
    apply kills (f := fun t => star ((B t).mulVec u)) (c := 0) hp
    · intro i
      exact (Complex.conjCLE.toContinuousLinearMap.analyticAt _).comp (ha.mulVec u i)
    · filter_upwards [hf, hpol] with t hft ht
      rw [zero_smul]
      apply projector_kills a (H t) ht
      rw [← hft]
      exact ⟨u, hu, rfl⟩
    · rw [zero_smul, dV_star]
      exact projector_kills a (H 0) h₀ p (dV_mem_step hb hv hu)
  have he : dM P v * H 0 = 0 := by
    ext i j
    by_cases hj : p ≤ a j
    · exact congrFun (upper _ (piece_le_step hj (column_in_piece a (H 0) j))) i
    · have h := h₀.realForm _ _ (column_in_piece a (H 0) j)
      have hh := lower _ (piece_le_step (by omega : w + 1 - p ≤ w - a j) h)
      rw [star_star] at hh
      exact congrFun hh i
  change dM P v = 0
  rw [← mul_one (dM P v), ← mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h₀.basis),
    ← mul_assoc, he, zero_mul]

/-- A zero period differential forces the derivative of every real
projector entry to vanish in the given marking. -/
theorem hasFDerivAt_projector_zero (hb : HorizontalFrame a H B)
    (hpol : ∀ᶠ t in 𝓝 (0 : Vec d), Polarized w a Q (H t))
    (hk : flagKernel a B = Set.univ) (p : ℤ) (i j : Fin r) :
    HasFDerivAt (fun t => projector a (H t) p i j) (0 : Vec d →L[ℝ] ℂ) 0 := by
  have ha : AnalyticMatrix B 0 := fun k l => (hb.analytic k l).restrictScalars
  have hp := analytic_projector a ha hb.flags.self_of_nhds.1
    (hb.flags.mono (fun _ ht => ht.2)) hpol p i j
  have hz : fderiv ℝ (fun t => projector a (H t) p i j) 0 = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    exact congrArg (fun M : Mat r => M i j) (dM_projector hb hpol (hk.symm ▸ Set.mem_univ v) p)
  rw [← hz]
  exact hp.differentiableAt.hasFDerivAt

/-- Recover the step as the fixed space of the projector. -/
theorem mem_step_iff_projector (H : Mat r) (h : H.det ≠ 0) (p : ℤ) (x : Vec r) :
    x ∈ step a H p ↔ (projector a H p).mulVec x = x := by
  refine ⟨projector_fixes a H h p, fun hx => ?_⟩
  rw [← hx, projector, op, ← mulVec_mulVec, ← mulVec_mulVec]
  refine ⟨_, fun i hi => ?_, rfl⟩
  change ¬ p ≤ a i at hi
  rw [mulVec_diagonal, above, if_neg hi, zero_mul]

theorem pointGroup_eq_of_projectors {A C : Mat r} (ha : A.det ≠ 0) (hc : C.det ≠ 0)
    (he : ∀ p, projector a A p = projector a C p) :
    pointGroup w a A = pointGroup w a C := by
  have hop (s : ℤ → ℂ) : op a A s = op a C s := by
    ext i j
    rw [op_eq_sum, op_eq_sum]
    simp only [he]
  have ht (z : ℂ) : torusOperator w a A z = torusOperator w a C z :=
    hop (fun p => z ^ p * (star z) ^ (w - p))
  simp only [pointGroup, hodgeTorus_eq_range w a A ha, hodgeTorus_eq_range w a C hc, ht]

end ZilberPink.FlatFlag

namespace ZilberPink.Coordinates.ProjectiveModel

open Filter
open scoped Topology

/-- Holomorphicity of a plot at the origin also gives plots centered
at all nearby points. -/
theorem Plot.eventually_plot {X : Type*} [TopologicalSpace X] {n d : ℕ}
    {M : ProjectiveModel X n} {f : Vec d → X} (hf : M.Plot f) :
    ∀ᶠ t in 𝓝 (0 : Vec d), M.Plot (fun v => f (t + v)) := by
  obtain ⟨j, hj, ha⟩ := hf
  filter_upwards [hj.eventually_nhds, ha.eventually_analyticAt] with t ht ha'
  have hs : AnalyticAt ℂ (fun v : Vec d => t + v) 0 := analyticAt_const.add analyticAt_id
  have he : Tendsto (fun v : Vec d => t + v) (𝓝 0) (𝓝 t) := by
    simpa using hs.continuousAt.tendsto
  exact ⟨j, he.eventually ht, ha'.comp_of_eq hs (add_zero t)⟩

end ZilberPink.Coordinates.ProjectiveModel

namespace ZilberPink.Coordinates.Variation

open Filter Set ZilberPink.FlatFlag ZilberPink.SplitAnalytic
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r d : ℕ}
  {M : ProjectiveModel X n} (V : Variation M r) {Z Y : Subvariety X}
  {U : Set (Vec d)} {f : Vec d → X} {i : X} {x y : Vec d}

/-- On an open preconnected plot in one marking all Hodge projectors
are constant if the ambient subvariety has period rank zero. -/
theorem projector_eq_of_period_zero (hp : V.data.p Z = 0) (ho : IsOpen U)
    (hc : IsPreconnected U) (hz : ∀ t ∈ U, f t ∈ (Z : Set X))
    (hi : ∀ t ∈ U, f t ∈ V.patch i) (hf : ∀ t ∈ U, M.Plot (fun v => f (t + v)))
    (hx : x ∈ U) (hy : y ∈ U) (p : ℤ) :
    projector V.label (V.H i (f x)) p = projector V.label (V.H i (f y)) p := by
  ext k l
  let g := fun t => projector V.label (V.H i (f t)) p k l
  have hd (t : Vec d) (ht : t ∈ U) : HasFDerivAt g (0 : Vec d →L[ℝ] ℂ) t := by
    let F := fun v => f (t + v)
    have hu : ∀ᶠ v in 𝓝 (0 : Vec d), t + v ∈ U := by
      apply (continuous_const.add continuous_id : Continuous (fun v : Vec d => t + v)).continuousAt
      simpa using ho.mem_nhds ht
    have hi' : ∀ᶠ v in 𝓝 (0 : Vec d), F v ∈ V.patch i := hu.mono (fun _ hv => hi _ hv)
    obtain ⟨B, hb⟩ := V.transversality i d F (hf t ht) hi'
    have hk := V.flagKernel_eq_univ_of_period_zero hp (hf t ht) (hu.mono (fun _ hv => hz _ hv))
      hi'.self_of_nhds hb
    have hp' := hi'.mono (fun v hv => V.polarized i (F v) hv)
    have h : HasFDerivAt (fun v => g (t + v)) (0 : Vec d →L[ℝ] ℂ) 0 :=
      hasFDerivAt_projector_zero hb hp' hk p k l
    have hs : HasFDerivAt (fun v : Vec d => v - t) (ContinuousLinearMap.id ℝ (Vec d)) t :=
      (hasFDerivAt_id t).sub_const t
    rw [← sub_self t] at h
    simpa [Function.comp_def] using h.comp (f := fun v => v - t) t hs
  exact ho.is_const_of_fderiv_eq_zero hc
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt) (fun _ ht => (hd _ ht).fderiv)
    hx hy

/-- The full Hodge filtration is constant throughout a marked
preconnected parameter region with period rank zero. -/
theorem step_eq_of_period_zero (hp : V.data.p Z = 0) (ho : IsOpen U)
    (hc : IsPreconnected U) (hz : ∀ t ∈ U, f t ∈ (Z : Set X))
    (hi : ∀ t ∈ U, f t ∈ V.patch i) (hf : ∀ t ∈ U, M.Plot (fun v => f (t + v)))
    (hx : x ∈ U) (hy : y ∈ U) (p : ℤ) :
    step V.label (V.H i (f x)) p = step V.label (V.H i (f y)) p := by
  ext v
  rw [mem_step_iff_projector _ (V.polarized i _ (hi x hx)).basis,
    mem_step_iff_projector _ (V.polarized i _ (hi y hy)).basis,
    V.projector_eq_of_period_zero hp ho hc hz hi hf hx hy]

/-- Vanishing period rank gives constancy of the entire flag as a
germ along any plot in the subvariety. One neighborhood works for
all filtration indices. -/
theorem eventually_step_eq_of_period_zero (hp : V.data.p Z = 0) (hf : M.Plot f)
    (hz : ∀ᶠ t in 𝓝 (0 : Vec d), f t ∈ (Z : Set X)) (hi : f 0 ∈ V.patch i) :
    ∀ᶠ t in 𝓝 (0 : Vec d), ∀ p, step V.label (V.H i (f t)) p =
      step V.label (V.H i (f 0)) p := by
  have hm := hf.eventually_of_near (V.openPatch i _ hi)
  obtain ⟨ε, he, hb⟩ := Metric.mem_nhds_iff.mp (hz.and (hm.and hf.eventually_plot))
  filter_upwards [Metric.ball_mem_nhds (0 : Vec d) he] with t ht
  exact V.step_eq_of_period_zero hp Metric.isOpen_ball (Metric.isConnected_ball he).isPreconnected
    (fun _ hu => (hb hu).1) (fun _ hu => (hb hu).2.1) (fun _ hu => (hb hu).2.2)
    ht (Metric.mem_ball_self he)

theorem pointGroup_eq_of_period_zero (hp : V.data.p Z = 0) (ho : IsOpen U)
    (hc : IsPreconnected U) (hz : ∀ t ∈ U, f t ∈ (Z : Set X))
    (hi : ∀ t ∈ U, f t ∈ V.patch i) (hf : ∀ t ∈ U, M.Plot (fun v => f (t + v)))
    (hx : x ∈ U) (hy : y ∈ U) :
    pointGroup V.weight V.label (V.H i (f x)) = pointGroup V.weight V.label (V.H i (f y)) :=
  pointGroup_eq_of_projectors (V.polarized i _ (hi x hx)).basis (V.polarized i _ (hi y hy)).basis
    (V.projector_eq_of_period_zero hp ho hc hz hi hf hx hy)

/-- The point-group dimension is independent of the marking. Its
constancy therefore continues across the whole parameter region. -/
theorem dimPointLie_constant_of_period_zero (hp : V.data.p Z = 0) (ho : IsOpen U)
    (hc : IsPreconnected U) (hz : ∀ t ∈ U, f t ∈ (Z : Set X))
    (hf : ∀ t ∈ U, M.Plot (fun v => f (t + v))) (hx : x ∈ U) (hy : y ∈ U) :
    V.dimPointLie (f x) = V.dimPointLie (f y) := by
  let g := fun t : U => V.dimPointLie (f t)
  have hloc : IsLocallyConstant g := by
    apply (IsLocallyConstant.iff_eventually_eq g).mpr
    intro t
    have hu : ∀ᶠ v in 𝓝 (t : Vec d), v ∈ U := ho.mem_nhds t.property
    obtain ⟨ε, he, hb⟩ := Metric.mem_nhds_iff.mp (hu.and (V.marking_near_plot (hf t t.property)))
    have ht : (t : Vec d) ∈ Metric.ball (t : Vec d) ε := Metric.mem_ball_self he
    have hO : {v : U | (v : Vec d) ∈ Metric.ball (t : Vec d) ε} ∈ 𝓝 t :=
      (Metric.isOpen_ball.preimage continuous_subtype_val).mem_nhds ht
    filter_upwards [hO] with v hv
    have hG := V.pointGroup_eq_of_period_zero hp Metric.isOpen_ball
      (Metric.isConnected_ball he).isPreconnected (fun _ hh => hz _ (hb hh).1)
      (fun _ hh => (hb hh).2) (fun _ hh => hf _ (hb hh).1) hv ht
    have hL : V.chartLieSpace (hb hv).2 = V.chartLieSpace (hb ht).2 := by
      apply SetLike.coe_injective
      exact congrArg lie hG
    unfold g dimPointLie
    rw [V.chart_finrank (hb hv).2, V.chart_finrank (hb ht).2, hL]
  haveI : PreconnectedSpace U := Subtype.preconnectedSpace hc
  exact hloc.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨y, hy⟩

/-- Every point realizes the global group maximum at period rank zero
when the subvariety has a connected analytic cover. -/
theorem dimPointLie_eq_of_period_zero (h : AnalyticCover M (Z : Set X)) (hp : V.data.p Z = 0)
    {x : X} (hx : x ∈ (Z : Set X)) : V.dimPointLie x = V.data.g Z := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨k, t, ht, rfl⟩ := C.covers hx
  have hc := fun i => V.localRanks_of_connected (hC i).1 (hC i).2.1 (hC i).2.2
  haveI : Nonempty (C.chart k).U := ⟨⟨t, ht⟩⟩
  obtain ⟨u, hu⟩ := (V.global_ranks_on_charts C hc k).2.nonempty
  exact (V.dimPointLie_constant_of_period_zero hp (hC k).1 (hC k).2.1.isPreconnected
    (fun _ hv => C.lands k hv) (hC k).2.2 ht u.property).trans hu

/-- For nested subvarieties only the larger one needs an analytic
cover and zero period rank. -/
theorem group_eq_of_period_zero (h : AnalyticCover M (Y : Set X))
    (hp : V.data.p Y = 0) (hle : Z ≤ Y) : V.data.g Z = V.data.g Y := by
  obtain ⟨x, hx, he⟩ := (V.group_isGreatest Z).1
  exact he.symm.trans (V.dimPointLie_eq_of_period_zero h hp (hle hx))

end ZilberPink.Coordinates.Variation
