import ZilberPink.CompactCounts.Counting
import ZilberPink.GlobalCounts.Counting
import ZilberPink.GlobalCounts.Germ

/-!
# Subpower counting near a crossing

Principal logarithms and one common scalar at each height cutoff put
the samples in a fixed compact set. The stationary germ bound applies
to the analytic filtration equations there. Passing to coordinatewise
roots returns the estimate to the original disk, with a radius
independent of the counting exponent.
-/

namespace ZilberPink.Coordinates.HorizontalDimension

theorem SubpowerCount.mono {X : Type} {S T : Set X} {D : X → ℕ} (h : SubpowerCount T D)
    (hs : S ⊆ T) : SubpowerCount S D := by
  intro ε hε
  obtain ⟨C, hC, h⟩ := h ε hε
  refine ⟨C, hC, ?_⟩
  intro H hH U
  obtain ⟨ht, hc⟩ := h H hH
  have hu : U ⊆ {x ∈ T | (D x : ℝ) ≤ H} := fun _ hx => ⟨hs hx.1, hx.2⟩
  exact ⟨ht.subset hu, (Nat.cast_le.mpr (Set.ncard_le_ncard hu ht)).trans hc⟩

end ZilberPink.Coordinates.HorizontalDimension

namespace ZilberPink.Coordinates.ManyDisk

open Matrix JointCusp HodgeMinors EndHodge Filter Set HorizontalDimension RationalAdvance GradeProjection
open scoped Topology Matrix.Norms.Elementwise
noncomputable section
variable {A : ModelObj} {k d r : ℕ} {V : Variation A.M r} {f : Disk k d → A.X}

/-- Distinct optimal base points with an immersive chart at some
preimage off the coordinate hyperplanes. -/
def divisorPoints (V : Variation A.M r) (Y : Subvariety A.X) (f : Disk k d → A.X) (j : Fin A.n)
    (ψ : Disk k d → Vec A.n) (δ : ℝ) : Set A.X :=
  {y | ZilberPink.point y ∈ optima V.data.e (inside (Y : Set A.X)) ∧
    ∃ x : Disk k d, f x = y ∧ ‖x‖ ≤ δ ∧ (∀ i, x.1 i ≠ 0) ∧
      (∀ᶠ t in 𝓝 x, A.M.rep (f t) j ≠ 0 ∧ A.M.chart j (f t) = ψ t) ∧
      Function.Injective (fderiv ℂ ψ x)}

section PowerCover

def ChartBound (P : V.PowerCusp f) (Y : Subvariety A.X) (j : Fin A.n) (ψ : Disk k d → Vec A.n)
    (R δ : ℝ) (e : ℕ) : Prop :=
  ∀ m : ℕ, ∃ B : ℝ, 1 ≤ B ∧ ∀ H ≥ B, ∀ {I : Type} (x : I → Sample k d r) (E : Finset I),
    (∀ i ∈ E, x i ∈ domain P Y j ψ R ∧ ‖(x i).1‖ ≤ δ ∧ ‖pack (x i).2.1‖ ≤ 1 ∧
      ‖(x i).2.2.1‖ ≤ 1 ∧ ‖(x i).2.2.2‖ ≤ 1) →
    Cuts.Single (param ∘ x) E → (∀ i ∈ E, BoundedRatios (pack (x i).2.1) (H^m)) →
    InjOn (fun i => ψ (x i).1) E → (E.card : ℝ) ≤ B * H^e

/-- Choose principal logarithms on a disk small enough that each lift
lies deep in the strip and each reciprocal has norm at most one. -/
private theorem principal_lift (B : ℝ) (hB : 1 < B) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ x : Disk k d, ‖x‖ ≤ D → (∀ i, x.1 i ≠ 0) →
      ∃ u : Vec k, (∀ i, u i ≠ 0 ∧ Complex.exp ((u i)⁻¹) = x.1 i ∧ |((u i)⁻¹).im| ≤ 2 * Real.pi) ∧
        ‖u‖ ≤ 1 ∧ lifted (logValue u) x ∈ region k d ∧
        (∀ i, B ≤ (logValue u i).im) ∧ (∀ i, |(logValue u i).re| ≤ 1) ∧ ‖x.2‖ < ε := by
  have ha := eventually_nhdsWithin_iff.mp (logCoord_im.eventually (eventually_ge_atTop (max B (1 / ‖turn‖))))
  obtain ⟨D, hD, h⟩ := Metric.mem_nhds_iff.mp ha
  let U := min D (min ε 1)
  have hu : 0 < U := by unfold U; positivity
  refine ⟨U / 2, half_pos hu, fun x hx ht => ?_⟩
  obtain ⟨hx, hy⟩ := max_lt_iff.mp (hx.trans_lt (half_lt_self hu))
  let u : Vec k := fun i => (Complex.log (x.1 i))⁻¹
  let z : Vec k := fun i => logCoord (x.1 i)
  have hh (i) : max B (1 / ‖turn‖) ≤ (z i).im := by
    have hn := ((norm_le_pi_norm x.1 i).trans_lt hx).trans_le (min_le_left D (min ε 1))
    exact h (mem_ball_zero_iff.mpr hn) (ht i)
  have hz i : B ≤ (z i).im := (le_max_left ..).trans (hh i)
  have he i : turn * z i = Complex.log (x.1 i) := mul_inv_cancel_left₀ turn_ne _
  have hv i : 1 ≤ ‖Complex.log (x.1 i)‖ := by
    rw [← he, norm_mul, mul_comm]
    apply (div_le_iff₀ (norm_pos_iff.mpr turn_ne)).mp
    exact ((le_max_right ..).trans (hh i)).trans (Complex.im_le_norm _)
  have hu' : logValue u = z := by
    funext i
    simp only [logValue, u, inv_inv, ← he, mul_div_cancel_left₀ _ turn_ne]
  have hy' := hy.trans_le (min_le_right D (min ε 1))
  refine ⟨u, fun i => ?_, (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_, ?_⟩
  · have hne := norm_pos_iff.mp (zero_lt_one.trans_le (hv i))
    refine ⟨inv_ne_zero hne, by simpa only [u, inv_inv] using Complex.exp_log (ht i), ?_⟩
    rw [show (u i)⁻¹ = Complex.log (x.1 i) from inv_inv _, Complex.log_im]
    exact (Complex.abs_arg_le_pi _).trans (by linarith only [Real.pi_pos])
  · rw [show u i = (Complex.log (x.1 i))⁻¹ from rfl, norm_inv]
    exact inv_le_one_of_one_le₀ (hv i)
  rw [hu']
  exact ⟨⟨fun i => (zero_lt_one.trans hB).trans_le (hz i), mem_ball_zero_iff.mpr (hy'.trans_le (min_le_right ..))⟩,
    hz, fun i => logCoord_re (x.1 i), hy'.trans_le (min_le_left ..)⟩

variable {P : V.PowerCusp f} {Y : Subvariety A.X} {j : Fin A.n} {ψ : Disk k d → Vec A.n}
    {δ : ℝ} {e : ℕ}

/-- Use one common scaling factor at each height cutoff. -/
theorem ChartBound.subpower (h : ChartBound P Y j ψ (2 * Real.pi) δ e) (hδ : 0 < δ) (hk : 0 < k) :
    ∃ D : ℝ, 0 < D ∧ SubpowerCount (divisorPoints V Y (place P) j ψ D)
      (GradingProjector.separationCost V Y) := by
  classical
  obtain ⟨L, ε, C, hL, hε, hC, hscale⟩ := P.witness_scale hk 1
  obtain ⟨D, hD, hlift⟩ := principal_lift (k := k) (d := d) L hL hε
  refine ⟨min δ D, lt_min hδ hD, fun η hη => ProjectiveModel.subpower_of_card_bounds (C := e) ?_ η hη⟩
  intro m
  obtain ⟨B, hB, hb⟩ := h (m * 3 + 1)
  refine ⟨max C B, hC.trans (le_max_left ..), fun H hH E hE => ?_⟩
  have hC' := (le_max_left C B).trans hH
  have hH' := hC.trans hC'
  obtain ⟨a, ha, han, hh⟩ := hscale (H^m) (one_le_pow₀ hH')
  have hv (i : E) : ∃ x : Sample k d r, place P x.1 = i.val ∧
      (x ∈ domain P Y j ψ (2 * Real.pi) ∧ ‖x.1‖ ≤ δ ∧ ‖pack x.2.1‖ ≤ 1 ∧ ‖x.2.2.1‖ ≤ 1 ∧ ‖x.2.2.2‖ ≤ 1) ∧
      param x = (fun _ => a) ∧ BoundedRatios (pack x.2.1) (H^(m * 3 + 1)) := by
    obtain ⟨⟨ho, t, he, ht, hne, hψ, hi⟩, hc⟩ := hE i.val i.property
    obtain ⟨u, hu, hun, hz, hz', hz'', hy⟩ := hlift t (ht.trans (min_le_right ..)) hne
    have hf := (value_lifted P (down_logValue fun i => (hu i).2.1)).trans he
    obtain ⟨S⟩ := P.exists_separating (Y := Y) hz (by rwa [hf])
    obtain ⟨hl, hb⟩ := hh _ hz hz' hz'' hy (by rwa [hf]) S.witness
    let x : Sample k d r := (t, a • S.val, u, a)
    refine ⟨x, he, ⟨⟨hu, ha, he.symm ▸ ho, hψ, hi, hz, S, rfl⟩, ht.trans (min_le_left ..), hl, hun, han⟩, rfl, hb.mono ?_⟩
    rw [pow_succ' H (m * 3), pow_mul]
    exact mul_le_mul_of_nonneg_right hC' (by positivity)
  choose x he hx hp hW using hv
  have hu : Function.Injective (fun i => ψ (x i).1) := by
    intro i i' h
    have hi := (hx i).1.2.2.2.1.self_of_nhds
    have hi' := (hx i').1.2.2.2.1.self_of_nhds
    have hh := A.M.eq_of_chart_eq hi.1 hi'.1 (hi.2.trans (h.trans hi'.2.symm))
    exact Subtype.ext ((he i).symm.trans (hh.trans (he i')))
  have hc := hb H ((le_max_right ..).trans hH) x Finset.univ (fun i _ => hx i)
    (fun i _ j _ => (hp i).trans (hp j).symm) (fun i _ => hW i) hu.injOn
  simp only [Finset.card_univ, Fintype.card_coe] at hc
  exact hc.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))

end PowerCover

private theorem analytic_param (z : Sample k d r) : AnalyticAt ℂ param z :=
  analyticAt_pi_iff.mpr fun _ => analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd)

private theorem domain_preserves {P : V.PowerCusp f} {Y : Subvariety A.X} {j : Fin A.n}
    {ψ : Disk k d → Vec A.n} {R : ℝ} {z : Sample k d r} (hz : z ∈ domain P Y j ψ R)
    (hfr : Frames P z.1) :
    Preserves z.2.1 V.label (JointCusp.action P.N (logValue z.2.2.1) * P.F z.1) := by
  obtain ⟨he, ha, _, _, _, hl, M, hm⟩ := hz
  rw [hm, preserves_smul_iff ha, hfr.iff (down_logValue (fun i => (he i).2.1))]
  exact P.witness_preserves hl M.witness

/-- Choose the radius before the height exponent. The allowed matrix, scaling
factor and reciprocal logarithms range over compact sets. -/
theorem compact (P : V.PowerCusp f) (Y : Subvariety A.X) (j : Fin A.n)
    (ψ : Disk k d → Vec A.n) (R : ℝ)
    (hf : ∀ x, x.1 ∈ PuncturedCube.region k → x.2 ∈ Metric.ball 0 1 → A.M.AnalyticSource f x)
    (hψ : AnalyticAt ℂ ψ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ChartBound P Y j ψ R δ (MultiLog.exponent ((r * r) * (r * r)) k) := by
  have h₀ : ∀ᶠ x in 𝓝 (0 : Disk k d), AnalyticAt ℂ ψ x ∧ AnalyticAt ℂ P.F x ∧
      (P.F x).det ≠ 0 ∧ ∀ᶠ y in 𝓝 x, Frames P y := by
    have ha := P.unwinds.analytic
    exact hψ.eventually_analyticAt.and (ha.eventually_analyticAt.and
      ((ha.continuousAt.eventually (continuous_id.matrix_det.continuousAt.eventually_ne P.unwinds.det)).and
        (eventually_eventually_nhds.mpr (near_frames P))))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp h₀
  let δ := ε/2
  let e := (unpackEquiv (r * r)).toContinuousLinearEquiv
  let K := Metric.closedBall (0 : Disk k d) δ ×ˢ (e '' Metric.closedBall 0 1) ×ˢ
    Metric.closedBall (0 : Vec k) 1 ×ˢ Metric.closedBall (0 : ℂ) 1
  have hK : IsCompact K := (isCompact_closedBall _ _).prod
    (((isCompact_closedBall _ _).image e.continuous).prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)))
  have hk (z : Sample k d r) (hz : z ∈ K) : AnalyticAt ℂ ψ z.1 ∧ AnalyticAt ℂ P.F z.1 ∧
      (P.F z.1).det ≠ 0 ∧ ∀ᶠ y in 𝓝 z.1, Frames P y :=
    hball (Metric.closedBall_subset_ball (half_lt_self hε) hz.1)
  let S := domain P Y j ψ R ∩ K
  let v (z : Sample k d r) := ψ z.1
  let w (z : Sample k d r) := pack z.2.1
  let t (z : Sample k d r) := z.1.1
  let u (z : Sample k d r) := z.2.2.1
  have hv (z : Sample k d r) (hz : z ∈ K) : AnalyticAt ℂ v z :=
    ((hk z hz).1).comp analyticAt_fst
  have hM (z : Sample k d r) : AnalyticAt ℂ (fun y : Sample k d r => y.2.1) z :=
    analyticAt_fst.comp analyticAt_snd
  have hw (z : Sample k d r) : AnalyticAt ℂ w z := (e.symm.toContinuousLinearMap.analyticAt _).comp (hM z)
  have ht (z : Sample k d r) : AnalyticAt ℂ t z :=
    analyticAt_fst.comp analyticAt_fst
  have hu (z : Sample k d r) : AnalyticAt ℂ u z :=
    analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd)
  have he : ∀ z ∈ S, ∀ i, u z i ≠ 0 ∧ Complex.exp ((u z i)⁻¹) = t z i ∧ |((u z i)⁻¹).im| ≤ R :=
    fun _ hz => hz.1.1
  have hr (z : Sample k d r) (hz : z ∈ K) : ∃ W : Set (Sample k d r), ComplexGerms.ZerosAt W z ∧
      (∀ᶠ y in 𝓝 z, y ∈ S → y ∈ W) ∧ (∀ᶠ y in 𝓝 z, y ∈ S → MultiLog.Stationary W v w param t u y) := by
    obtain ⟨C, hC, hc⟩ := analytic_cone A Y j (hv z hz)
    let D := {y : Sample k d r | (∀ i, u y i ≠ 0) → Preserves y.2.1 V.label
      (JointCusp.action P.N (logValue (u y)) * P.F y.1)}
    have hD : ComplexGerms.ZerosAt D z := many_log_zeros V.label P.logs.commute P.logs.nilp
      ((hk z hz).2.1.comp analyticAt_fst) (hk z hz).2.2.1 (hu z) (hM z)
    refine ⟨C ∩ D, hC.inter hD, .of_forall ?_, .of_forall ?_⟩
    · intro y hy
      have hy' := hy.1.2.2
      obtain ⟨hj, hψ'⟩ := hy'.2.1.self_of_nhds
      exact ⟨(hc y _ hj hψ').mpr (hy'.1.1 rfl), fun _ => domain_preserves hy.1 (hk y hy.2).2.2.2.self_of_nhds⟩
    intro y hy l q g hg hg₀ hW hi hp hd b c hc' heq hq
    subst y
    have hx := (analyticAt_fst.comp hg).continuousAt.tendsto
    have hfr := hx.eventually (hk _ hy.2).2.2.2
    have hY : ∀ᶠ a in 𝓝 0, place P (g a).1 ∈ (Y : Set A.X) := by
      filter_upwards [hW, hx.eventually hy.1.2.2.2.1] with a ha hchart
      exact (hc (g a) _ hchart.1 hchart.2).mp ha.1
    have hn : ∀ᶠ a in 𝓝 0, ∀ i, u (g a) i ≠ 0 := eventually_all.mpr fun i =>
      (analyticAt_pi_iff.mp ((hu _).comp hg) i).continuousAt.eventually_ne (he _ hy i).1
    exact stationary hf hg hy.1 (hk _ hy.2).1 hfr hY
      (hW.and hn |>.mono fun _ h => h.1.2 h.2) hi hp hd c hc' heq hq
  refine ⟨δ, half_pos hε, fun m => ?_⟩
  obtain ⟨B, hB, hcount⟩ := MultiLog.compact k hK inter_subset_right hv (fun z _ => hw z)
    (fun z _ => analytic_param z) (fun z _ => ht z) (fun z _ => hu z) R he hr m
  refine ⟨B, hB, ?_⟩
  intro H hH I x E hE hp hw hi
  refine hcount H hH x E ?_ hp hw hi
  intro i hi
  obtain ⟨hs, hx, hm, hu, ha⟩ := hE i hi
  exact ⟨hs, mem_closedBall_zero_iff.mpr hx, ⟨_, mem_closedBall_zero_iff.mpr hm, unpack_pack _⟩,
    mem_closedBall_zero_iff.mpr hu, mem_closedBall_zero_iff.mpr ha⟩

/-- Count distinct optimal points on the immersive part of the extended chart,
with a radius independent of the subpower exponent. -/
theorem subpower (P : V.PowerCusp f) (Y : Subvariety A.X) (j : Fin A.n) (ψ : Disk k d → Vec A.n)
    (hf : ∀ x, x.1 ∈ PuncturedCube.region k → x.2 ∈ Metric.ball 0 1 → A.M.AnalyticSource f x)
    (hψ : AnalyticAt ℂ ψ 0) (hk : 0 < k) :
    ∃ D : ℝ, 0 < D ∧ SubpowerCount (divisorPoints V Y (place P) j ψ D)
      (GradingProjector.separationCost V Y) := by
  obtain ⟨δ, hδ, h⟩ := compact P Y j ψ (2 * Real.pi) hf hψ
  exact h.subpower hδ hk

/-! ## Lifting to the power cover -/

private def ramify (m : Fin k → ℕ) (x : Disk k d) : Disk k d := (power m x.1, x.2)

private theorem analytic_ramify (m : Fin k → ℕ) (x : Disk k d) : AnalyticAt ℂ (ramify m) x :=
  (analyticAt_pi_iff.mpr fun i => (analyticAt_pi_iff.mp analyticAt_fst i).pow (m i)).prod analyticAt_snd

private theorem ramify_zero (m : Fin k → ℕ) (hm : ∀ i, 0 < m i) : ramify (d := d) m 0 = 0 := by
  exact Prod.ext (funext fun i => zero_pow (hm i).ne') rfl

private theorem ramify_immersive (m : Fin k → ℕ) (hm : ∀ i, 0 < m i) {x : Disk k d} (hx : ∀ i, x.1 i ≠ 0) :
    Function.Injective (fderiv ℂ (ramify m) x) := by
  let L (i : Fin k) : Disk k d →L[ℂ] ℂ := (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℂ _ _)
  let c (i : Fin k) := (m i : ℂ)* x.1 i ^ (m i-1)
  have hc (i) : c i ≠ 0 := mul_ne_zero (by exact_mod_cast (hm i).ne') (pow_ne_zero _ (hx i))
  have hu : HasFDerivAt (fun x : Disk k d => power m x.1) (ContinuousLinearMap.pi (fun i => c i • L i)) x := by
    apply hasFDerivAt_pi.mpr
    intro i
    simpa only [nsmul_eq_mul] using ((L i).hasFDerivAt (x := x)).pow (m i)
  have hv := hu.prodMk hasFDerivAt_snd
  unfold ramify
  rw [hv.fderiv]
  intro u v he
  have he₂ := congrArg Prod.snd he
  refine Prod.ext ?_ he₂
  funext i
  exact mul_left_cancel₀ (hc i) (congrArg (fun t : Disk k d => t.1 i) he)

private theorem ramify_lift (m : Fin k → ℕ) (hm : ∀ i, 0 < m i) {D : ℝ} (hD : 0 < D) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : Disk k d, ‖x‖ ≤ δ → (∀ i, x.1 i ≠ 0) →
      ∃ t : Disk k d, ‖t‖ ≤ D ∧ (∀ i, t.1 i ≠ 0) ∧ ramify m t = x := by
  have h : ∀ᶠ R in 𝓝 (0 : ℝ), ∀ i, R < D^m i :=
    eventually_all.mpr fun i => eventually_lt_nhds (pow_pos hD _)
  obtain ⟨R, hR, hr⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨min D (R / 2), lt_min hD (half_pos hR), fun x hx hne => ?_⟩
  have hh : ∀ i, ‖x‖ < D^m i := by
    apply hr
    rw [mem_ball_zero_iff, norm_norm]
    exact (hx.trans (min_le_right ..)).trans_lt (half_lt_self hR)
  choose z hz using fun i => IsAlgClosed.exists_pow_nat_eq (x.1 i) (hm i)
  have hn (i) : z i ≠ 0 := fun h => hne i (by rw [← hz, h, zero_pow (hm i).ne'])
  have hb (i) : ‖z i‖ ≤ D := by
    by_contra! h
    have he := pow_lt_pow_left₀ h hD.le (hm i).ne'
    rw [← norm_pow, hz] at he
    exact he.not_ge ((norm_le_pi_norm x.1 i).trans ((le_max_left ..).trans (hh i).le))
  exact ⟨(z, x.2), max_le ((pi_norm_le_iff_of_nonneg hD.le).mpr hb)
    ((le_max_right ..).trans (hx.trans (min_le_left ..))), hn, Prod.ext (funext hz) rfl⟩

/-- The disk radius depends only on the fixed data, even as the
positive exponent in the count varies. -/
theorem subpower_divisor (V : Variation A.M r) (Y : Subvariety A.X) (f : Disk k d → A.X) (j : Fin A.n)
    (ψ : Disk k d → Vec A.n) (hk : 0 < k)
    (hf : ∀ x, x.1 ∈ PuncturedCube.region k → x.2 ∈ Metric.ball 0 1 → A.M.AnalyticSource f x)
    (hψ : AnalyticAt ℂ ψ 0) :
    ∃ δ : ℝ, 0 < δ ∧ SubpowerCount (divisorPoints V Y f j ψ δ) (GradingProjector.separationCost V Y) := by
  obtain ⟨P⟩ := V.exists_powerCusp hk hf
  let w := ramify (d := d) P.m
  let ξ := ψ ∘ w
  have hξ : AnalyticAt ℂ ξ 0 := hψ.comp_of_eq (analytic_ramify P.m 0) (ramify_zero P.m P.positive)
  obtain ⟨D, hD, h⟩ := subpower P Y j ξ hf hξ hk
  obtain ⟨R, hR, hr⟩ := ramify_lift (d := d) P.m P.positive hD
  obtain ⟨L, hL, hl⟩ := Metric.mem_nhds_iff.mp hψ.eventually_analyticAt
  refine ⟨min R (L / 2), lt_min hR (half_pos hL), h.mono ?_⟩
  rintro y ⟨ho, x, hx, hn, hne, he, hi⟩
  obtain ⟨t, ht, ht', hw⟩ := hr x (hn.trans (min_le_left ..)) hne
  have h₁ : AnalyticAt ℂ ψ (w t) := by
    rw [show w t = x from hw]
    exact hl (mem_ball_zero_iff.mpr ((hn.trans (min_le_right ..)).trans_lt (half_lt_self hL)))
  have h₂ := analytic_ramify P.m t
  refine ⟨ho, t, (congrArg f hw).trans hx, ht, ht', ?_, ?_⟩
  · have hu : Tendsto w (𝓝 t) (𝓝 x) := hw ▸ h₂.continuousAt.tendsto
    exact hu.eventually he
  rw [show ξ = ψ ∘ w from rfl, fderiv_comp t h₁.differentiableAt h₂.differentiableAt, show w t = x from hw]
  exact hi.comp (ramify_immersive P.m P.positive ht')

end
end ZilberPink.Coordinates.ManyDisk
