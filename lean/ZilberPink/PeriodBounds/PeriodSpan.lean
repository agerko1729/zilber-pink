import ZilberPink.CuspEquationsData
import ZilberPink.MarkedImage
import ZilberPink.PeriodBounds.FlagLine
import ZilberPink.PeriodBounds.Thickening

/-!
# A single change of marking on a transverse germ

Pointwise path transport gives countably many possible rational changes.
Baire and analytic continuation give one change on a neighborhood in the
transverse variables. It may depend on the punctured parameter.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Matrix Set JointCusp Energy.Hermitian.EndCover
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {X : Type} [TopologicalSpace X] {n r d : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r)

private theorem coherent_matching_in (D : Set (RationalChange r)) {g : Vec d → X} (hg : M.Plot g)
    {B : Vec d → Mat r} (hB : AnalyticAt ℂ B 0)
    (h : ∀ᶠ u in 𝓝 0, (B u).det ≠ 0 ∧ ∃ e ∈ D,
      ∀ p, step V.label (e.l * B u) p = step V.label (V.H (g 0) (g u)) p) :
    ∃ e ∈ D, ∀ᶠ u in 𝓝 0,
      ∀ p, step V.label (e.l * B u) p = step V.label (V.H (g 0) (g u)) p := by
  obtain ⟨C, hC⟩ := V.transversality (g 0) d g hg
    (hg.eventually_of_near (V.openPatch _ _ (V.covers (g 0))))
  have ha : AnalyticAt ℂ C 0 := analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr (hC.analytic i)
  let f (e : RationalChange r) u := flagMatch V.label (e.l * B u) (C u)
  obtain ⟨R, hR, hb⟩ := Metric.mem_nhds_iff.mp
    ((hB.eventually_analyticAt.and ha.eventually_analyticAt).and (h.and hC.flags))
  let W := Metric.ball (0 : Vec d) R
  have hf (e : RationalChange r) : AnalyticOnNhd ℂ (f e) W := by
    intro u hu
    have he := ((LinearMap.mulLeft ℂ e.l).toContinuousLinearMap.analyticAt _).comp (hb hu).1.1
    exact analyticAt_flagMatch _ (fun i j => analyticAt_pi_iff.mp (analyticAt_pi_iff.mp he i) j)
      (fun i j => analyticAt_pi_iff.mp (analyticAt_pi_iff.mp (hb hu).1.2 i) j)
  have he (e : RationalChange r) (u : Vec d) (hu : u ∈ W) :
      f e u = 0 ↔ ∀ p, step V.label (e.l * B u) p = step V.label (V.H (g 0) (g u)) p := by
    obtain ⟨⟨hd, _⟩, hc, hstep⟩ := (hb hu).2
    have hm : (e.l * B u).det ≠ 0 := by rw [det_mul]; exact mul_ne_zero e.det_left_ne_zero hd
    simpa only [f, hstep, Function.comp_apply] using flagMatch_eq_zero V.label hm hc
  have ho : IsOpen W := Metric.isOpen_ball
  letI : Nonempty W := ⟨⟨0, Metric.mem_ball_self hR⟩⟩
  letI : BaireSpace W := ho.baireSpace
  let S (e : D) := {u : W | f e.val u = 0}
  have hc (e : D) : IsClosed (S e) :=
    isClosed_eq (continuousOn_iff_continuous_restrict.mp (hf e).continuousOn) continuous_const
  have hs : ⋃ e, S e = univ := eq_univ_of_forall fun u => by
    obtain ⟨e, he', h⟩ := (hb u.property).2.1.2
    exact mem_iUnion.mpr ⟨⟨e, he'⟩, (he e u u.property).mpr h⟩
  obtain ⟨e, u, hu⟩ := nonempty_interior_of_iUnion_of_closed hc hs
  have hz : ∀ᶠ t in 𝓝 u.val, f e t = 0 := by
    rw [← ho.nhdsWithin_eq u.property, ← eventually_nhds_subtype_iff W u]
    exact mem_interior_iff_mem_nhds.mp hu
  have hy := (hf e).eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball _ _).isPreconnected u.property hz
  exact ⟨e, e.property, (ho.eventually_mem (Metric.mem_ball_self hR)).mono fun t ht => (he e t ht).mp (hy ht)⟩

private theorem PowerCusp.coherent {k : ℕ} {f : Vec k × Vec d → X} {V : Variation M r}
    (P : V.PowerCusp f) {z : Vec k} (hz : z ∈ HalfplaneProduct.upper k)
    {g : Vec d → X} (hg : M.Plot g) (he : ∀ u, f (power P.m (down z), u) = g u) :
    ∃ e : RationalChange r, ∀ᶠ u in 𝓝 0,
      ∀ p, step V.label (e.l * P.H (z,u)) p = step V.label (V.H (g 0) (g u)) p := by
  have hz' : (z, (0 : Vec d)) ∈ region k d := ⟨hz, Metric.mem_ball_self zero_lt_one⟩
  have hq : AnalyticAt ℂ (fun u : Vec d => (z,u)) 0 := analyticAt_const.prod analyticAt_id
  obtain ⟨B, hB, hb⟩ := ((P.pencils.marked _ hz').comp hq).frame
  have hh : ∀ᶠ u in 𝓝 0, (B u).det ≠ 0 ∧ ∃ e : RationalChange r,
      ∀ p, step V.label (e.l * B u) p = step V.label (V.H (g 0) (g u)) p := by
    filter_upwards [hb, Metric.ball_mem_nhds (0 : Vec d) zero_lt_one,
      hg.eventually_of_near (V.openPatch _ _ (V.covers (g 0)))] with u hu hu' hp
    have hc := P.transport (z,u) ⟨hz, hu'⟩
    rw [he] at hc
    obtain ⟨γ, hγ⟩ := hc
    let E := V.transition hp (V.covers (g u))
    let T := V.transportChange γ
    refine ⟨hu.1, E * T⁻¹, fun p => ?_⟩
    change T.l * V.H (g u) (g u) = P.H (z,u) at hγ
    calc
      _ = (E * T⁻¹).l.mulVec '' step V.label (B u) p := columnSpace_mul ..
      _ = step V.label ((E * T⁻¹).l * P.H (z,u)) p := by rw [hu.2 p]; exact (columnSpace_mul ..).symm
      _ = step V.label (E.l * V.H (g u) (g u)) p := by rw [← hγ, ← mul_assoc, ← RationalChange.mul_l, inv_mul_cancel_right]
      _ = _ := (columnSpace_mul ..).trans (V.transition_step hp (V.covers (g u)) p)
  obtain ⟨e, _, he'⟩ := V.coherent_matching_in univ hg hB (by simpa only [mem_univ, true_and] using hh)
  refine ⟨e, ?_⟩
  filter_upwards [hb, he'] with u hu hv p
  rw [← hv p]
  exact (columnSpace_mul ..).trans ((congrArg (e.l.mulVec '' ·) (hu.2 p).symm).trans (columnSpace_mul ..).symm)

/-- After a power cover, a single holomorphic frame up to the center
represents every transverse flag germ up to an invertible constant
in the transverse variables. -/
theorem exists_coherent_frame {c : ℂ × Vec d → X}
    (h : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ u : Vec d, ‖u‖ < 1 → M.AnalyticSource c (t,u)) :
    ∃ (R : ℝ) (m : ℕ) (F : ℂ × Vec d → Mat r),
      0 < R ∧ 0 < m ∧ AnalyticAt ℂ F 0 ∧ (F 0).det ≠ 0 ∧
      ∀ᶠ t in 𝓝[≠] (0 : ℂ),
        let g := fun u => c (powerDisk 0 R m t, u)
        ∃ A : Mat r, A.det ≠ 0 ∧ ∀ᶠ u in 𝓝 0,
          ∀ p, step V.label (A * F (t,u)) p = step V.label (V.H (g 0) (g u)) p := by
  obtain ⟨R, hR, hgood⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
  let q := fun x : Vec 1 × Vec d => (powerDisk 0 R 1 (x.1 0), x.2)
  let f := c ∘ q
  have hf (x : Vec 1 × Vec d) (hx : x.1 ∈ PuncturedCube.region 1) (hu : x.2 ∈ Metric.ball 0 1) :
      M.AnalyticSource f x := by
    have ha : AnalyticAt ℂ q x := ((analytic_powerDisk 0 R 1 _).comp
      (analyticAt_pi_iff.mp analyticAt_fst 0)).prod analyticAt_snd
    have ht : (q x).1 ∈ Metric.ball 0 R := by
      rw [mem_ball_zero_iff]
      simpa [q, powerDisk, abs_of_pos hR] using mul_lt_mul_of_pos_left (hx 0).2 hR
    have hn : (q x).1 ≠ 0 := by simp [q, powerDisk, (hx 0).1, hR.ne']
    intro e b hb he
    exact hgood ht hn x.2 (mem_ball_zero_iff.mp hu) (q ∘ b) (ha.comp_of_eq hb he) (congrArg q he)
  obtain ⟨P⟩ := V.exists_powerCusp (by decide) hf
  let s := fun t : ℂ => (fun _ : Fin 1 => t)
  let a := fun x : ℂ × Vec d => (s x.1, x.2)
  have ha : AnalyticAt ℂ a 0 := (analyticAt_pi_iff.mpr fun _ => analyticAt_fst).prod analyticAt_snd
  let F := P.F ∘ a
  refine ⟨R, P.m 0, F, hR, P.positive 0, P.unwinds.analytic.comp_of_eq ha rfl, P.unwinds.det, ?_⟩
  have hb : ∀ᶠ x : ℂ × Vec d in 𝓝 (0,0), ∀ z, down z = s x.1 →
      ∀ p, step V.label (action P.N z * F x) p = step V.label (P.H (z,x.2)) p :=
    ha.continuousAt.eventually P.unwinds.branches
  rw [nhds_prod_eq] at hb
  filter_upwards [hb.curry.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)] with t hb hn ht g
  have hs : s t ∈ PuncturedCube.region 1 := fun _ => ⟨hn, mem_ball_zero_iff.mp ht⟩
  let z := lifts (s t)
  have hz : down z = s t := down_lifts fun i => (hs i).1
  have he (u) : f (power P.m (down z), u) = g u := by simp [f, q, g, hz, powerDisk, power, s]
  have hg : M.Plot g := by
    have hw := down_mem (scale_mem P.positive (lifts_upper hs))
    rw [down_scale] at hw
    have hp : M.AnalyticSource f (power P.m (down z), 0) :=
      hf _ hw (Metric.mem_ball_self zero_lt_one)
    rw [← funext he]
    exact hp (fun u => (power P.m (down z), u)) (analyticAt_const.prod analyticAt_id) rfl
  obtain ⟨e, he'⟩ := P.coherent (lifts_upper hs) hg he
  refine ⟨e.l * action P.N z, by rw [det_mul]; exact mul_ne_zero e.det_left_ne_zero (action_det P.logs.commute z), ?_⟩
  filter_upwards [hb, he'] with u hu hv p
  rw [mul_assoc, ← hv p]
  exact (columnSpace_mul ..).trans ((congrArg (e.l.mulVec '' ·) (hu z hz p)).trans (columnSpace_mul ..).symm)

end
end ZilberPink.Coordinates.Variation

/-!
## Flat span of a projective germ

On a connected ball a linear equation on an analytic germ holds
throughout the ball. The smallest linear space containing the germ
therefore transports along the overlaps, even if a projective change
of generator includes a varying scalar.
-/

namespace ZilberPink.Coordinates.HorizontalDimension

open Set Filter Matrix Module
open scoped Topology
noncomputable section

variable {B : ModelObj} {d r s : ℕ} (G : B.M.CoverProjection d)
  (V : Variation G.sourceModel.M r) (rep : Mat r → Mat s)
  (h : G.sourceModel.X → Vec d → Vec s)

def ProjectiveOverlap : Prop :=
  ∀ x, G.sourceModel.M.Near x fun y => ∀ hy : y ∈ V.patch x,
    ∃ c : Vec d → ℂ, AnalyticAt ℂ c 0 ∧ c 0 ≠ 0 ∧
      (fun t => h x (projection G y - projection G x + t)) =ᶠ[𝓝 0]
        fun t => c t • (rep (V.transition hy (V.covers y)).l).mulVec (h y t)

structure SpanGerm where
  m : ℕ
  pos : 0 < m
  I : G.sourceModel.X → Vec m →ₗ[ℂ] Vec s
  R : G.sourceModel.X → Vec s →ₗ[ℂ] Vec m
  left : ∀ x, (R x).comp (I x) = LinearMap.id
  recover : ∀ x, ∀ᶠ t in 𝓝 0, I x (R x (h x t)) = h x t
  full : ∀ x (W : Submodule ℂ (Vec m)), (∀ᶠ t in 𝓝 0, R x (h x t) ∈ W) → W = ⊤
  overlap : ∀ x, G.sourceModel.M.Near x fun y => ∀ hy : y ∈ V.patch x,
    (I y).range.map (rep (V.transition hy (V.covers y)).l).mulVecLin = (I x).range

private theorem exists_span {v : Vec d → Vec s} (hv : AnalyticAt ℂ v 0) :
    ∃ L : Submodule ℂ (Vec s), ∀ᶠ u in 𝓝 0, ∀ S : Submodule ℂ (Vec s),
      L ≤ S ↔ ∀ᶠ t in 𝓝 0, v (u + t) ∈ S := by
  obtain ⟨r, hr, ha⟩ := Metric.mem_nhds_iff.mp hv.eventually_analyticAt
  let U := Metric.ball (0 : Vec d) r
  refine ⟨Submodule.span ℂ (v '' U), ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : Vec d) hr] with u hu S
  rw [Submodule.span_le]
  constructor
  · intro h
    have ht : Tendsto (fun t => u + t) (𝓝 0) (𝓝 u) := by
      simpa using (continuous_const.add continuous_id : Continuous (fun t => u + t)).tendsto 0
    exact (ht.eventually (Metric.isOpen_ball.mem_nhds hu)).mono fun _ hu' => h (mem_image_of_mem _ hu')
  intro h
  obtain ⟨P, hP⟩ := S.subtype.exists_leftInverse_of_injective S.ker_subtype
  let A := (S.subtype.comp P).toContinuousLinearMap
  have he : A ∘ v =ᶠ[𝓝 u] v := by
    have ht : Tendsto (fun t => t - u) (𝓝 u) (𝓝 0) := by
      simpa using (continuous_id.sub continuous_const : Continuous (fun t => t - u)).tendsto u
    filter_upwards [ht.eventually h] with t ht
    rw [add_comm, sub_add_cancel] at ht
    exact congrArg Subtype.val (LinearMap.congr_fun hP ⟨v t, ht⟩)
  have hw : AnalyticOnNhd ℂ (A ∘ v) U := fun _ hx => (A.analyticAt _).comp (ha hx)
  rintro _ ⟨t, ht, rfl⟩
  rw [← hw.eqOn_of_preconnected_of_eventuallyEq (fun _ hx => ha hx) (convex_ball _ _).isPreconnected hu he ht]
  exact (P (v t)).property

theorem near_projection (x : G.sourceModel.X) {P : Vec d → Prop} (hP : ∀ᶠ u in 𝓝 0, P u) :
    G.sourceModel.M.Near x (fun y => P (projection G y - projection G x)) := by
  have ht := ((continuous_projection G).tendsto (G.sourceModel.M.point x)).sub
    (tendsto_const_nhds (x := projection G x))
  simp only [Function.comp_apply, ProjectiveModel.value_point, sub_self] at ht
  exact (G.sourceModel.M.eventually_point_iff x _).mp (ht.eventually hP)

theorem exists_spanGerm (hu : ∀ A : Mat r, A.det ≠ 0 → (rep A).det ≠ 0)
    (ha : ∀ x, AnalyticAt ℂ (h x) 0) (hn : ∀ x, h x 0 ≠ 0)
    (ho : ProjectiveOverlap G V rep h) : Nonempty (SpanGerm G V rep h) := by
  let M := G.sourceModel.M
  choose L hL using fun x => exists_span (ha x)
  have hL₀ (x) (S : Submodule ℂ (Vec s)) : L x ≤ S ↔ ∀ᶠ t in 𝓝 0, h x t ∈ S := by
    simpa only [zero_add] using (hL x).self_of_nhds S
  have hover (x) : M.Near x fun y => ∀ hy : y ∈ V.patch x,
      (L y).map (rep (V.transition hy (V.covers y)).l).mulVecLin = L x := by
    have hv := near_projection G x (hL x)
    refine (hv.and (ho x)).mono fun y hy hp => ?_
    obtain ⟨c, hc, hc', he⟩ := hy.2 hp
    let T := (rep (V.transition hp (V.covers y)).l).mulVecLin
    have hh (S : Submodule ℂ (Vec s)) : L x ≤ S ↔ (L y).map T ≤ S := by
      rw [hy.1 S, Submodule.map_le_iff_le_comap, hL₀]
      apply eventually_congr
      filter_upwards [he, hc.continuousAt.eventually_ne hc'] with t ht hn
      rw [ht]
      exact S.smul_mem_iff hn
    exact le_antisymm ((hh _).mp le_rfl) ((hh _).mpr le_rfl)
  let dim := fun x => finrank ℂ (L x)
  have hdim : IsLocallyConstant (dim ∘ M.value) := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun z => ?_
    let x := M.value z
    apply (M.eventually_point_iff x (fun t => dim (M.value t) = dim x)).mpr
    refine ((hover x).and (V.openPatch _ _ (V.covers x))).mono fun y hy => ?_
    let e := V.transition hy.2 (V.covers y)
    have he := (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (hu e.l e.det_left_ne_zero))
    let A := LinearEquiv.ofBijective (rep e.l).mulVecLin
      ⟨mulVec_injective_iff_isUnit.mpr he, mulVec_surjective_iff_isUnit.mpr he⟩
    exact (A.finrank_map_eq (L y)).symm.trans (congrArg (fun S : Submodule ℂ (Vec s) => finrank ℂ S) (hy.1 hy.2))
  letI := M.pathConnected_points
  obtain ⟨x₀, _⟩ := (whole G.sourceModel.X).isIrreducible.1
  let m := dim x₀
  have hm (x) : finrank ℂ (L x) = m := hdim.apply_eq_of_preconnectedSpace (M.point x) (M.point x₀)
  have hp : 0 < m := Nat.pos_of_ne_zero fun he =>
    hn x₀ ((hL₀ x₀ ⊥).mp (Submodule.finrank_eq_zero.mp he).le).self_of_nhds
  let E x := (finBasisOfFinrankEq ℂ (L x) (hm x)).equivFun
  let I x := (L x).subtype.comp (E x).symm.toLinearMap
  have hi (x) : (I x).range = L x := by simp [I, LinearMap.range_comp]
  have hj (x) : Function.Injective (I x) := Subtype.val_injective.comp (E x).symm.injective
  choose R hR using fun x => (I x).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr (hj x))
  have he (x) (u) : R x (I x u) = u := LinearMap.congr_fun (hR x) u
  refine ⟨⟨m, hp, I, R, hR, ?_, ?_, ?_⟩⟩
  · intro x
    filter_upwards [(hL₀ x _).mp (hi x).ge] with t ht
    obtain ⟨w, hw⟩ := ht
    rw [← hw, he]
  · intro x W hw
    have hk := (hL₀ x (W.comap (R x))).mpr hw
    refine top_unique fun w _ => ?_
    have hmem : R x (I x w) ∈ W := hk ((hi x).le ⟨w, rfl⟩)
    rwa [he] at hmem
  intro x
  simpa only [hi] using hover x

end
end ZilberPink.Coordinates.HorizontalDimension

/-!
## Local generators of the period flag line

Changing the filtration frame multiplies the generator by a holomorphic
unit. The same holds in a thickened disk at each fixed punctured parameter
after a transverse change of scale and of marking.
-/

namespace ZilberPink.Coordinates.HorizontalDimension.FlagLine

open Filter Matrix Energy.Hermitian.EndCover
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {B : ModelObj} {d r : ℕ}

/-- Two holomorphic lifts of the same projective germ differ by
a holomorphic unit, computed as a ratio in a nonvanishing coordinate. -/
theorem proportional_germ (a : Fin r → ℤ) {P Q : Vec d → Mat r}
    (hP : AnalyticAt ℂ P 0) (hQ : AnalyticAt ℂ Q 0)
    (h : ∀ᶠ u in 𝓝 0, (P u).det ≠ 0 ∧ (Q u).det ≠ 0 ∧ ∀ p, step a (P u) p = step a (Q u) p) :
    ∃ c : Vec d → ℂ, AnalyticAt ℂ c 0 ∧ c 0 ≠ 0 ∧
      (fun u => generator a (Q u)) =ᶠ[𝓝 0] fun u => c u • generator a (P u) := by
  obtain ⟨i, hi⟩ : ∃ i, generator a (P 0) i ≠ 0 := by
    by_contra! he
    exact ne_zero a h.self_of_nhds.1 (funext he)
  have hp := analyticAt_pi_iff.mp ((analyticAt a _).comp hP) i
  have hq := analyticAt_pi_iff.mp ((analyticAt a _).comp hQ) i
  let c := fun u => generator a (Q u) i / generator a (P u) i
  have he : ∀ᶠ u in 𝓝 0, c u ≠ 0 ∧ generator a (Q u) = c u • generator a (P u) := by
    filter_upwards [h, hp.continuousAt.eventually_ne hi] with u hu hn
    obtain ⟨z, hz, he⟩ := proportional a hu.1 hu.2.1 hu.2.2
    have hc : c u = z := by unfold c; rw [he, Pi.smul_apply, smul_eq_mul]; exact mul_div_cancel_right₀ _ hn
    exact hc.symm ▸ ⟨hz, he⟩
  exact ⟨c, hq.div hp hi, he.self_of_nhds.1, he.mono fun _ hu => hu.2⟩

variable (G : B.M.CoverProjection d) (V : Variation G.sourceModel.M r)

private theorem exists_frame (x : G.sourceModel.X) :
    ∃ A, HorizontalFrame V.label (V.H x ∘ localCoord G x) A := by
  have h := localCoord_plot G x
  exact V.transversality x d _ h
    (h.eventually_of_near ((localCoord_zero G x).symm ▸ V.openPatch _ _ (V.covers x)))

def localFrame (x : G.sourceModel.X) : Vec d → Mat r := (exists_frame G V x).choose

theorem localFrame_spec (x : G.sourceModel.X) :
    HorizontalFrame V.label (V.H x ∘ localCoord G x) (localFrame G V x) :=
  (exists_frame G V x).choose_spec

theorem analytic_localFrame (x : G.sourceModel.X) : AnalyticAt ℂ (localFrame G V x) 0 :=
  analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr ((localFrame_spec G V x).analytic i)

def period (x : G.sourceModel.X) : Vec d → Vec (size V.label) := generator V.label ∘ localFrame G V x

theorem analytic_period (x : G.sourceModel.X) : AnalyticAt ℂ (period G V x) 0 :=
  (analyticAt V.label _).comp (analytic_localFrame G V x)

theorem period_ne (x : G.sourceModel.X) : period G V x 0 ≠ 0 :=
  ne_zero V.label (localFrame_spec G V x).flags.self_of_nhds.1

theorem period_overlap : ProjectiveOverlap G V (rep V.label) (period G V) := by
  intro x
  have hs := near_projection G x ((analytic_localFrame G V x).eventually_analyticAt.and
    (localFrame_spec G V x).flags.eventually_nhds)
  refine (hs.and (localCoord_overlap G x)).mono fun y hy hp => ?_
  let e := V.transition hp (V.covers y)
  let a := projection G y - projection G x
  let q := fun u => a + u
  have hq : AnalyticAt ℂ q 0 := analyticAt_const.add analyticAt_id
  have h0 : q 0 = a := add_zero _
  let P := fun t => e.l * localFrame G V y t
  let Q := localFrame G V x ∘ q
  have hP : AnalyticAt ℂ P 0 :=
    ((LinearMap.mulLeft ℂ e.l).toContinuousLinearMap.analyticAt _).comp (analytic_localFrame G V y)
  have hQ : AnalyticAt ℂ Q 0 := hy.1.1.comp_of_eq hq h0
  have hh := ((V.openPatch x y hp).and (V.openPatch y y (V.covers y))).and
    (V.locallyConstant x y y hp (V.covers y))
  have hw := (localCoord_plot G y).eventually_of_near ((localCoord_zero G y).symm ▸ hh)
  rw [localCoord_zero] at hw
  have hz : ∀ᶠ u in 𝓝 0, (P u).det ≠ 0 ∧ (Q u).det ≠ 0 ∧
      ∀ p, step V.label (P u) p = step V.label (Q u) p := by
    filter_upwards [hw, hy.2, (localFrame_spec G V y).flags,
      (h0 ▸ hq.continuousAt.tendsto).eventually hy.1.2] with u hu he h₁ h₂
    have hT : (V.transition hu.1.1 hu.1.2).l = e.l := congrArg (fun A => A.map (Int.castRingHom ℂ)) hu.2
    refine ⟨by unfold P; rw [det_mul]; exact mul_ne_zero e.det_left_ne_zero h₁.1, h₂.1, fun p => ?_⟩
    calc
      _ = e.l.mulVec '' step V.label (localFrame G V y u) p := columnSpace_mul ..
      _ = step V.label (V.H x (localCoord G y u)) p := by rw [h₁.2 p, ← hT]; exact V.transition_step _ _ p
      _ = _ := by rw [he]; exact (h₂.2 p).symm
  obtain ⟨c, hc, hn, he⟩ := proportional_germ V.label hP hQ hz
  refine ⟨c, hc, hn, ?_⟩
  simpa only [P, Q, q, a, e, period, Function.comp_apply, generator_mul] using he

theorem exists_periodSpan : Nonempty (SpanGerm G V (rep V.label) (period G V)) :=
  exists_spanGerm G V _ _ (fun _ => det_ne V.label) (analytic_period G V) (period_ne G V) (period_overlap G V)

/-- Along a meromorphic disk the transverse generators have a jointly
holomorphic representative after a power cover. The left change of
coordinates is constant only in the transverse variables. -/
theorem period_disk {b : ℂ → G.sourceModel.X}
    (hb : ∀ᶠ t in 𝓝[≠] (0 : ℂ), G.sourceModel.M.HolomorphicCurveAt b t)
    (hm : G.sourceModel.M.MeromorphicCurveAt b 0) :
    ∃ (R : ℝ) (k N : ℕ) (v : ℂ × Vec d → Vec (size V.label)),
      0 < R ∧ 0 < k ∧ AnalyticAt ℂ v 0 ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ),
        let z := powerDisk 0 R k t
        ∃ A : Mat (size V.label), A.det ≠ 0 ∧ ∃ c : Vec d → ℂ, AnalyticAt ℂ c 0 ∧ c 0 ≠ 0 ∧
          (fun u => v (t,u)) =ᶠ[𝓝 0] fun u => c u • A.mulVec (period G V (b z) (z^N • u)) := by
  obtain ⟨N, _, f, hf⟩ := exists_thickening G hb hm
  have ha : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ u : Vec d, ‖u‖ < 1 → G.sourceModel.M.AnalyticSource f (t,u) :=
    hf.mono fun _ ht u hu => analytic_source_of_chart G (ht.2 u hu).2
  obtain ⟨R, k, F, hR, hk, hF, hd, hc⟩ := V.exists_coherent_frame ha
  let p := powerDisk 0 R k
  have hp : Tendsto p (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have := (analytic_powerDisk 0 R k 0).continuousAt.tendsto
      rw [powerDisk_zero hk] at this
      exact this.mono_left nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin] with t ht
    change t ≠ 0 at ht
    simp [p, powerDisk, hR.ne', ht]
  have hu : ∀ᶠ y : ℂ × Vec d in 𝓝 (0,0), AnalyticAt ℂ F y ∧ (F y).det ≠ 0 :=
    hF.eventually_analyticAt.and
      (hF.continuousAt.eventually (continuous_id.matrix_det.continuousAt.eventually_ne hd))
  rw [nhds_prod_eq] at hu
  refine ⟨R, k, N, generator V.label ∘ F, hR, hk, (analyticAt V.label _).comp hF, ?_⟩
  filter_upwards [hp.eventually hf, hc, hu.curry.filter_mono nhdsWithin_le_nhds] with t hf hc hu z
  obtain ⟨A, hA, hstep⟩ := hc
  let q := fun u : Vec d => z^N • u
  have hq : AnalyticAt ℂ q 0 := (analyticAt_const (v := z^N)).fun_smul analyticAt_id
  have hq₀ : q 0 = 0 := smul_zero _
  let P := localFrame G V (b z) ∘ q
  let Q := fun u => A * F (t,u)
  have hP : AnalyticAt ℂ P 0 := (analytic_localFrame G V _).comp_of_eq hq hq₀
  have hQ : AnalyticAt ℂ Q 0 :=
    ((LinearMap.mulLeft ℂ A).toContinuousLinearMap.analyticAt _).comp
      (hu.self_of_nhds.1.comp (analyticAt_const.prod analyticAt_id))
  have he : ∀ᶠ u in 𝓝 0, (P u).det ≠ 0 ∧ (Q u).det ≠ 0 ∧
      ∀ l, step V.label (P u) l = step V.label (Q u) l := by
    filter_upwards [hu, hstep, thickening_slice G hf.1 hf.2,
      (hq₀ ▸ hq.continuousAt.tendsto).eventually (localFrame_spec G V (b z)).flags] with u hu hs he hh
    refine ⟨hh.1, by unfold Q; rw [det_mul]; exact mul_ne_zero hA hu.2, fun l => ?_⟩
    change ∀ l, step V.label (Q u) l = step V.label (V.H (f (p t,0)) (f (p t,u))) l at hs
    rw [hf.1, he] at hs
    exact (hh.2 l).trans (hs l).symm
  obtain ⟨c, hc, hn, he⟩ := proportional_germ V.label hP hQ he
  have hInv := (isUnit_iff_ne_zero.mp (A.isUnit_nonsing_inv_det (isUnit_iff_ne_zero.mpr hA)))
  refine ⟨rep V.label A⁻¹, det_ne V.label hInv, c, hc, hn, ?_⟩
  filter_upwards [he] with u he
  change generator V.label (F (t,u)) = c u • (rep V.label A⁻¹).mulVec (generator V.label (P u))
  rw [← mulVec_smul, ← he, ← generator_mul, show A⁻¹ * Q u = F (t,u) from
    nonsing_inv_mul_cancel_left A _ (isUnit_iff_ne_zero.mpr hA)]

end
end ZilberPink.Coordinates.HorizontalDimension.FlagLine
