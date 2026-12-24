import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Topology.Homotopy.Lifting
import ZilberPink.ADCRegular
import ZilberPink.AffinePrincipalProjection
import ZilberPink.BBTExistScalar
import ZilberPink.PeriodBounds.Forms
import ZilberPink.WallPlotSource

/-!
# Transverse perturbations of meromorphic disks

For a polynomial evaluated on a meromorphic disk, every term in its
change under a displacement by `t^m u` carries at least one such
factor. Large `m` therefore clears even a meromorphic weight.
-/

namespace ZilberPink.Coordinates.HorizontalDimension

open Filter MvPolynomial
open scoped Topology
noncomputable section

variable {d : ℕ} {a : ℂ → Vec d}

theorem analyticAt_perturb {x : ℂ × Vec d} (ha : AnalyticAt ℂ a x.1) (N : ℕ) :
    AnalyticAt ℂ (fun y : ℂ × Vec d => a y.1 + y.1^N • y.2) x :=
  (ha.comp analyticAt_fst).add ((analyticAt_fst.pow N).fun_smul analyticAt_snd)

private theorem meromorphic_eval (h : ∀ i, MeromorphicAt (fun t => a t i) 0)
    (p : MvPolynomial (Fin d) ℂ) : MeromorphicAt (fun t => eval (a t) p) 0 := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa only [eval_C] using MeromorphicAt.const c 0
  | add p q hp hq => simpa only [map_add] using hp.fun_add hq
  | mul_X p i hp => simpa only [map_mul,eval_X] using hp.fun_mul (h i)

private theorem eventually_clear {f : ℂ → ℂ} (hf : MeromorphicAt f 0) :
    ∀ᶠ m : ℕ in atTop, AnalyticAt ℂ (fun t => t^m * f t) 0 := by
  obtain ⟨n,hn⟩ := hf
  filter_upwards [eventually_ge_atTop n] with m hm
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  simp only [sub_zero,smul_eq_mul] at hn
  simpa only [pow_add,mul_right_comm,id_eq] using hn.fun_mul (analyticAt_id.pow k)

private def changeEval (a : ℂ → Vec d) (p : MvPolynomial (Fin d) ℂ) (m : ℕ) (x : ℂ × Vec d) :=
  eval (a x.1 + x.1^m • x.2) p - eval (a x.1) p

private theorem eventually_analytic_change (h : ∀ i, MeromorphicAt (fun t => a t i) 0)
    (p : MvPolynomial (Fin d) ℂ) {f : ℂ → ℂ} (hf : MeromorphicAt f 0) :
    ∀ᶠ m : ℕ in atTop, AnalyticAt ℂ (fun x : ℂ × Vec d => f x.1 * changeEval a p m x) 0 := by
  induction p using MvPolynomial.induction_on generalizing f with
  | C c =>
    simp only [changeEval,eval_C,sub_self,mul_zero]
    exact .of_forall fun _ => analyticAt_const
  | add p q hp hq =>
    filter_upwards [hp hf, hq hf] with m hm hn
    refine (hm.fun_add hn).congr (.of_forall fun x => ?_)
    simp only [changeEval,map_add]
    ring
  | mul_X p i hp =>
    filter_upwards [hp hf, hp (hf.fun_mul (h i)), eventually_clear (hf.fun_mul (meromorphic_eval h p))]
      with m hm hn hc
    have hi : AnalyticAt ℂ (fun x : ℂ × Vec d => x.2 i) 0 := analyticAt_pi_iff.mp analyticAt_snd i
    have hv : AnalyticAt ℂ (fun x : ℂ × Vec d => x.1^m) 0 := analyticAt_fst.pow m
    have hw : AnalyticAt ℂ (fun x : ℂ × Vec d => x.1^m * (f x.1 * eval (a x.1) p)) 0 :=
      hc.comp_of_eq analyticAt_fst rfl
    refine (hn.fun_add (((hv.fun_mul hm).fun_add hw).fun_mul hi)).congr (.of_forall fun x => ?_)
    simp only [changeEval,map_mul,eval_X,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring

/-- A sufficiently small power displacement stays in the given principal open,
uniformly in the closed unit polydisk of transverse directions. -/
theorem perturb_disk (p : MvPolynomial (Fin d) ℂ) (h : ∀ i, MeromorphicAt (fun t => a t i) 0)
    (hn : ∀ᶠ t in 𝓝[≠] (0 : ℂ), eval (a t) p ≠ 0) :
    ∃ N : ℕ, 0 < N ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ u : Vec d, ‖u‖ ≤ 1 →
      eval (a t + t^N • u) p ≠ 0 := by
  obtain ⟨m,hm⟩ := (eventually_analytic_change h p (meromorphic_eval h p).inv).exists
  have he := hm.continuousAt.eventually_ne (y := -1) (by simp [changeEval])
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨m+1,Nat.succ_pos _,?_⟩
  filter_upwards [hn,nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hε)] with t ht hs u hu hz
  have hu' : ‖t • u‖ ≤ ‖t‖ := by rw [norm_smul]; exact mul_le_of_le_one_right (norm_nonneg _) hu
  have ht' := mem_ball_zero_iff.mp hs
  apply he (show (t,t • u) ∈ Metric.ball 0 ε from mem_ball_zero_iff.mpr (max_lt ht' (hu'.trans_lt ht')))
  simp only [changeEval,smul_smul,← pow_succ,hz,zero_sub,mul_neg,Pi.inv_apply,inv_mul_cancel₀ ht]

end
end ZilberPink.Coordinates.HorizontalDimension

/-! ## Local coordinates from a finite projection -/

namespace ZilberPink.Coordinates.HorizontalDimension

open Set Function Filter
open scoped Topology
noncomputable section

variable {B : ModelObj} {d : ℕ} (G : B.M.CoverProjection d)

def projection (x : G.sourceModel.X) : Vec d := (G.proj (G.liftPoint x)).val

theorem projection_eq (x : G.sourceModel.X) (i : Fin d) :
    projection G x i = MvPolynomial.eval (G.sourceModel.M.chart G.j x) (G.equations i) :=
  G.eval_proj _ i

theorem continuous_projection : Continuous (projection G ∘ G.sourceModel.M.value) :=
  continuous_subtype_val.comp (G.cover.continuous.comp G.regionPoints.continuous)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {b : E → G.sourceModel.X} {z : E}

theorem analytic_projection (hb : AnalyticAt ℂ (G.sourceModel.M.chart G.j ∘ b) z) :
    AnalyticAt ℂ (projection G ∘ b) z := by
  apply analyticAt_pi_iff.mpr
  intro i
  simp only [comp_apply, projection_eq]
  exact AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp hb) (G.equations i)

theorem analytic_source_of_chart (hb : AnalyticAt ℂ (G.sourceModel.M.chart G.j ∘ b) z) :
    G.sourceModel.M.AnalyticSource b z :=
  fun _ hq he => ⟨G.j, .of_forall fun _ => G.coord_ne _ (b _).property, hb.comp_of_eq hq he⟩

private theorem exists_coord (x : G.sourceModel.X) :
    ∃ g : Vec d → G.sourceModel.X, G.sourceModel.M.Plot g ∧ g 0 = x ∧
      (∀ᶠ u in 𝓝 0, projection G (g u) = projection G x + u) ∧
      G.sourceModel.M.Near x (fun y => g (projection G y - projection G x) = y) := by
  classical
  let M := G.sourceModel.M
  let v := projection G x
  let f := projection G ∘ M.value
  have ho : IsOpenMap f := by
    have hv (v : Vec d) : AnalyticAt ℂ (fun w => MvPolynomial.eval w G.p) v :=
      AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp analyticAt_id) G.p
    have h : IsOpen {w : Vec d | MvPolynomial.eval w G.p ≠ 0} :=
      isOpen_ne_fun (continuous_iff_continuousAt.mpr fun w => (hv w).continuousAt) continuous_const
    exact h.isOpenMap_subtype_val.comp (G.cover.isOpenMap.comp G.regionPoints.isOpenMap)
  obtain ⟨a,ha,he⟩ := G.local_form (G.liftPoint x)
  have hf : ∀ᶠ y in 𝓝 (M.point x), M.chart G.j (M.value y) = a (f y) :=
    G.regionPoints.continuous.continuousAt.eventually he
  let H (w : Vec d) (y : G.sourceModel.X) := projection G y = w ∧ M.chart G.j y = a w
  have hw : ∀ᶠ w in 𝓝 v, ∃ y, H w y :=
    ho.nhds_le (M.point x) (hf.mono fun y h => ⟨M.value y, rfl, h⟩)
  let g u := if h : ∃ y, H (v + u) y then h.choose else x
  have ht : AnalyticAt ℂ (fun u : Vec d => v + u) 0 := analyticAt_const.add analyticAt_id
  have hg : ∀ᶠ u in 𝓝 0, H (v + u) (g u) := by
    filter_upwards [(add_zero v ▸ ht.continuousAt.tendsto).eventually hw] with u hu
    simpa only [g, dif_pos hu] using hu.choose_spec
  have hj (y : G.sourceModel.X) : M.rep y G.j ≠ 0 := G.coord_ne _ y.property
  have hplot : M.Plot g :=
    ⟨G.j, .of_forall fun u => hj (g u),
      (ha.comp_of_eq ht (add_zero v)).congr (hg.mono fun _ h => h.2.symm)⟩
  have hnear : M.Near x (fun y => g (projection G y - v) = y) := by
    apply (M.eventually_point_iff x (fun y => g (f y - v) = M.value y)).mp
    have hs : Tendsto (fun y => f y - v) (𝓝 (M.point x)) (𝓝 0) := by
      simpa only [show f (M.point x) = v from rfl, sub_self] using
        (show Continuous (fun y => f y - v) from (continuous_projection G).sub continuous_const).tendsto (M.point x)
    filter_upwards [hf, hs.eventually hg] with y hy hy'
    refine M.eq_of_chart_eq (hj _) (hj _) ?_
    exact hy'.2.trans (by rw [add_sub_cancel, hy])
  exact ⟨g, hplot, by simpa only [v, sub_self] using hnear.self, hg.mono fun _ h => h.1, hnear⟩

def localCoord (x : G.sourceModel.X) : Vec d → G.sourceModel.X := (exists_coord G x).choose

theorem localCoord_plot (x : G.sourceModel.X) : G.sourceModel.M.Plot (localCoord G x) :=
  (exists_coord G x).choose_spec.1

@[simp] theorem localCoord_zero (x : G.sourceModel.X) : localCoord G x 0 = x :=
  (exists_coord G x).choose_spec.2.1

theorem projection_localCoord (x : G.sourceModel.X) :
    ∀ᶠ u in 𝓝 0, projection G (localCoord G x u) = projection G x + u :=
  (exists_coord G x).choose_spec.2.2.1

theorem localCoord_projection (x : G.sourceModel.X) :
    G.sourceModel.M.Near x (fun y => localCoord G x (projection G y - projection G x) = y) :=
  (exists_coord G x).choose_spec.2.2.2

/-- Centered coordinates based on this projection differ by translation. -/
theorem localCoord_overlap (x : G.sourceModel.X) :
    G.sourceModel.M.Near x (fun y => localCoord G y =ᶠ[𝓝 0]
      fun u => localCoord G x (projection G y - projection G x + u)) := by
  let M := G.sourceModel.M
  let p (y : G.sourceModel.X) := localCoord G x (projection G y - projection G x) = y
  have h := ((M.eventually_point_iff x (fun t => p (M.value t))).mpr (localCoord_projection G x)).eventually_nhds
  have hh : M.Near x (fun y => M.Near y p) := (M.eventually_point_iff x
    (fun t => M.Near (M.value t) p)).mp (h.mono fun y hy => (M.eventually_point_iff _ _).mp hy)
  refine hh.mono fun y hy => ?_
  have hf := (localCoord_plot G y).eventually_of_near ((localCoord_zero G y).symm ▸ hy)
  filter_upwards [hf, projection_localCoord G y] with u hu he
  unfold p at hu
  rw [he, add_sub_right_comm] at hu
  exact hu.symm

end
end ZilberPink.Coordinates.HorizontalDimension

/-!
## Thickening a meromorphic disk through a finite projection

The transverse polydisk contracts onto its center, where the original
disk specifies the sheet. Lifting this homotopy gives a continuous lift.
The local inverses of the projection make the lift holomorphic.
-/

namespace ZilberPink.Coordinates.HorizontalDimension

open Set Function Filter unitInterval
open scoped Topology
noncomputable section

variable {B : ModelObj} {d : ℕ} (G : B.M.CoverProjection d) {b : ℂ → G.sourceModel.X}

private theorem lift_disk {N : ℕ} {U : Set ℂ} (ho : IsOpen U)
    (hb : ∀ t ∈ U, G.sourceModel.M.HolomorphicCurveAt b t)
    (hp : ∀ t ∈ U, ∀ u : Vec d, ‖u‖ ≤ 1 →
      MvPolynomial.eval (projection G (b t) + t^N • u) G.p ≠ 0) :
    ∃ c : ℂ × Vec d → G.sourceModel.X, ∀ t ∈ U, c (t,0) = b t ∧ ∀ u : Vec d, ‖u‖ < 1 →
      projection G (c (t,u)) = projection G (b t) + t^N • u ∧
        AnalyticAt ℂ (G.sourceModel.M.chart G.j ∘ c) (t,u) := by
  classical
  let X := U ×ˢ Metric.ball (0 : Vec d) 1
  let M := G.sourceModel.M
  let a := projection G ∘ b
  have hA (t) (ht : t ∈ U) : AnalyticAt ℂ (M.chart G.j ∘ b) t :=
    (hb t ht).analytic_chart (G.coord_ne _ (b t).property)
  let k : C(↥X, G.region) := ⟨fun x => G.liftPoint (b x.val.1), by
    apply continuous_iff_continuousAt.mpr
    intro x
    have h := ProjectiveModel.AnalyticSource.continuousAt (analytic_source_of_chart G (hA _ x.property.1))
    have hv : ContinuousAt (fun z : X => z.val.1) x := continuous_subtype_val.fst.continuousAt
    exact G.regionPoints.continuous.continuousAt.comp (h.comp_of_eq hv rfl)⟩
  let H (x : I × ↥X) := a x.2.val.1 + x.2.val.1^N • ((x.1 : ℝ) • x.2.val.2)
  have hH : Continuous H := by
    have h : Continuous (fun x : I × ↥X => a x.2.val.1) :=
      continuous_subtype_val.comp (G.cover.continuous.comp (k.continuous.comp continuous_snd))
    have hv : Continuous (fun x : I × ↥X => x.2.val) := continuous_subtype_val.comp continuous_snd
    exact h.add ((hv.fst.pow N).smul ((continuous_subtype_val.comp continuous_fst).smul hv.snd))
  have hn (x : I × ↥X) : MvPolynomial.eval (H x) G.p ≠ 0 := by
    apply hp x.2.val.1 x.2.property.1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg x.1.property.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) x.1.property.2).trans
      (mem_ball_zero_iff.mp x.2.property.2).le
  let F : C(I × ↥X, {v : Vec d // MvPolynomial.eval v G.p ≠ 0}) :=
    ⟨fun x => ⟨H x, hn x⟩, hH.subtype_mk _⟩
  have hinit (x : X) : F (0,x) = G.proj (k x) := by
    apply Subtype.ext
    change a x.val.1 + x.val.1^N • ((0 : ℝ) • x.val.2) = a x.val.1
    simp
  let L := G.cover.liftHomotopy F k hinit
  have he (s : I) (x : X) : (G.proj (L (s,x))).val = H (s,x) :=
    congrArg Subtype.val (congrFun (G.cover.liftHomotopy_lifts F k hinit) (s,x))
  have hzero (x : X) (hx : x.val.2 = 0) : L (1,x) = k x := by
    have h : G.proj ∘ (fun s : I => L (s,x)) = G.proj ∘ (fun _ => k x) := by
      funext s
      apply Subtype.ext
      change (G.proj (L (s,x))).val = a x.val.1
      simp [he, H, hx]
    exact congrFun (G.cover.eq_of_comp_eq (L.continuous.comp (continuous_id.prodMk continuous_const))
      continuous_const h 0 (G.cover.liftHomotopy_zero F k hinit x)) 1
  let y (z : ℂ × Vec d) := if h : z ∈ X then L (1,⟨z,h⟩) else G.liftPoint (b z.1)
  have hy (z : X) : y z = L (1,z) := dif_pos z.property
  have hc : ContinuousOn y X := by
    apply continuousOn_iff_continuous_restrict.mpr
    change Continuous (fun z : X => y z)
    simp only [hy]
    exact L.continuous.comp (continuous_const.prodMk continuous_id)
  let c z := M.value (G.regionPoints.symm (y z))
  have hval (z) : G.liftPoint (c z) = y z := G.regionPoints.apply_symm_apply _
  let v (z : ℂ × Vec d) := a z.1 + z.1^N • z.2
  have hv (z) (hz : z ∈ X) : (G.proj (y z)).val = v z := by
    rw [hy ⟨z,hz⟩, he]
    simp [H,v]
  refine ⟨c, fun t ht => ⟨?_, fun u hu => ?_⟩⟩
  · let z : X := ⟨(t,0),ht,Metric.mem_ball_self zero_lt_one⟩
    apply G.liftPoint_injective
    exact (hval _).trans ((hy z).trans (hzero z rfl))
  have hz : (t,u) ∈ X := ⟨ht,mem_ball_zero_iff.mpr hu⟩
  have hopen := (ho.prod Metric.isOpen_ball).mem_nhds hz
  obtain ⟨f,hf,hform⟩ := G.local_form (y (t,u))
  refine ⟨by rw [projection, hval, hv _ hz]; rfl, ?_⟩
  have ha : AnalyticAt ℂ v (t,u) := analyticAt_perturb (analytic_projection G (hA t ht)) N
  apply (hf.comp_of_eq ha (hv _ hz).symm).congr
  filter_upwards [hopen, (hc.continuousAt hopen).eventually hform] with z hz he
  rw [hv _ hz] at he
  exact he.symm

theorem exists_thickening (hb : ∀ᶠ t in 𝓝[≠] (0 : ℂ), G.sourceModel.M.HolomorphicCurveAt b t)
    (hm : G.sourceModel.M.MeromorphicCurveAt b 0) :
    ∃ N : ℕ, 0 < N ∧ ∃ c : ℂ × Vec d → G.sourceModel.X,
      ∀ᶠ t in 𝓝[≠] (0 : ℂ), c (t,0) = b t ∧ ∀ u : Vec d, ‖u‖ < 1 →
        projection G (c (t,u)) = projection G (b t) + t^N • u ∧
          AnalyticAt ℂ (G.sourceModel.M.chart G.j ∘ c) (t,u) := by
  have ha (i) : MeromorphicAt (fun t => projection G (b t) i) 0 := by
    simp_rw [projection_eq]
    exact hm.eval_chart G.j (G.equations i)
  obtain ⟨N,hN,hp⟩ := perturb_disk G.p ha (.of_forall fun t => (G.proj (G.liftPoint (b t))).property)
  obtain ⟨U,hU,ho,h0⟩ := mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp (hb.and hp))
  obtain ⟨c,hc⟩ := lift_disk G (ho.sdiff isClosed_singleton) (fun t ht => (hU ht.1 ht.2).1)
    (fun t ht => (hU ht.1 ht.2).2)
  refine ⟨N,hN,c,?_⟩
  filter_upwards [nhdsWithin_le_nhds (ho.mem_nhds h0), eventually_mem_nhdsWithin] with t ht ht'
  exact hc t ⟨ht,ht'⟩

/-- For fixed disk parameter, the transverse germ is the local
coordinate chart of the finite projection after a scalar dilation. -/
theorem thickening_slice {c : ℂ × Vec d → G.sourceModel.X} {x : G.sourceModel.X} {t : ℂ} {N : ℕ}
    (h0 : c (t,0) = x) (hc : ∀ u : Vec d, ‖u‖ < 1 → projection G (c (t,u)) = projection G x + t^N • u ∧
      AnalyticAt ℂ (G.sourceModel.M.chart G.j ∘ c) (t,u)) :
    (fun u => c (t,u)) =ᶠ[𝓝 0] fun u => localCoord G x (t^N • u) := by
  have ha : G.sourceModel.M.AnalyticSource c (t,0) := analytic_source_of_chart G (hc 0 (by simp)).2
  have h : G.sourceModel.M.Plot (fun u => c (t,u)) :=
    ha (fun u : Vec d => (t,u)) (analyticAt_const.prod analyticAt_id) rfl
  have he := h.eventually_of_near (h0.symm ▸ localCoord_projection G x)
  filter_upwards [he,Metric.ball_mem_nhds 0 zero_lt_one] with u hu hu'
  rw [h0, (hc _ (mem_ball_zero_iff.mp hu')).1, add_sub_cancel_left] at hu
  exact hu.symm

end
end ZilberPink.Coordinates.HorizontalDimension

/-! ## Algebraization on a finite projection by meromorphic disks -/

namespace ZilberPink.Coordinates.HorizontalDimension

open Set Function Filter
open scoped Topology
noncomputable section

variable {B : ModelObj} {d : ℕ} (G : B.M.CoverProjection d)

private theorem projection_germ (x : G.sourceModel.X) {v : Vec d → ℂ} (hv : AnalyticAt ℂ v 0) :
    G.sourceModel.M.GermAnalytic (fun y => v (projection G y - projection G x)) x := by
  have hp : G.sourceModel.M.GermAnalytic (projection G) x := by
    refine ⟨G.j, G.coord_ne _ x.property, fun z i => MvPolynomial.eval z (G.equations i),
      analyticAt_pi_iff.mpr fun i => ?_, G.sourceModel.M.near_of_forall x fun y => funext (projection_eq G y)⟩
    exact AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp analyticAt_id) (G.equations i)
  exact hp.comp (hv.comp_of_eq (analyticAt_id.sub analyticAt_const) (sub_self _))

/-- A locally principal analytic locus is algebraic when membership stabilizes
along every punctured holomorphic disk meromorphic at its center. -/
theorem closed_of_projection_disks {S : Set G.sourceModel.X}
    (ha : ∀ x, ∃ v : Vec d → ℂ, AnalyticAt ℂ v 0 ∧
      G.sourceModel.M.Near x (fun y => y ∈ S ↔ v (projection G y - projection G x) = 0))
    (hd : ∀ b : ℂ → G.sourceModel.X, (∀ᶠ t in 𝓝[≠] (0 : ℂ), G.sourceModel.M.HolomorphicCurveAt b t) →
      G.sourceModel.M.MeromorphicCurveAt b 0 →
      (∀ᶠ t in 𝓝[≠] (0 : ℂ), b t ∈ S) ∨ (∀ᶠ t in 𝓝[≠] (0 : ℂ), b t ∉ S)) : IsClosed S := by
  let M := G.sourceModel.M
  have hp : M.PlotPrincipal S := by
    intro e g hg
    obtain ⟨v, hv, he⟩ := ha (g 0)
    exact ⟨_, (projection_germ G _ hv).plot hg, hg.eventually_of_near he⟩
  apply hp.isClosed_of_meromorphic
  · apply isOpen_compl_iff.mp
    refine isOpen_iff_mem_nhds.mpr fun z hz => ?_
    obtain ⟨v, hv, he⟩ := ha (M.value z)
    have hn := (projection_germ G _ hv).continuousAt.eventually_ne (mt he.self.mpr hz)
    have hh : ∀ᶠ y in 𝓝 z, M.value y ∈ S ↔ v (projection G (M.value y) - projection G (M.value z)) = 0 :=
      (M.eventually_point_iff (M.value z) _).mpr he
    filter_upwards [hh, hn] with y hy hn
    exact mt hy.mp hn
  · intro b hb hm hf
    exact (hd b (ProjectiveModel.eventually_mem_unitDisk.mono hb) hm).resolve_right hf

variable {U : Set G.sourceModel.X} (ho : IsOpen U) [IrreducibleSpace U]

theorem scalar_projection_open (i : Fin d) :
    Scalar (G.sourceModel.openPart ho) (fun z => projection G z.val i) := by
  apply Scalar.of_ratio
  intro z
  refine ⟨G.j, G.coord_ne _ z.val.property, G.equations i, 1, .of_forall fun y => ?_⟩
  simp only [map_one, ne_eq, one_ne_zero, not_false_eq_true, div_one, true_and]
  exact projection_eq G y.val i

/-- Restriction to a nonempty open loses no meromorphic disks eventually lying
there. At the puncture the map to the open can be given any value. -/
private theorem mero_on_open {f : G.sourceModel.X → ℂ}
    (hf : Scalar (G.sourceModel.openPart ho) (f ∘ Subtype.val)) {b : ℂ → G.sourceModel.X}
    (hm : G.sourceModel.M.MeromorphicCurveAt b 0) (hu : ∀ᶠ t in 𝓝[≠] (0 : ℂ), b t ∈ U) :
    MeromorphicAt (f ∘ b) 0 := by
  classical
  let c (t : ℂ) : U := if h : b t ∈ U then ⟨b t, h⟩ else Classical.arbitrary U
  have he : ∀ᶠ t in 𝓝[≠] (0 : ℂ), (c t).val = b t :=
    hu.mono fun t ht => by simp [c, ht]
  have hc : (G.sourceModel.openPart ho).M.MeromorphicCurveAt c 0 := by
    obtain ⟨j, hj, ha⟩ := hm
    refine ⟨j, ?_, fun i => (ha i).congr ?_⟩
    · filter_upwards [he, hj] with t ht hn
      change G.sourceModel.M.rep (c t).val j ≠ 0
      rwa [ht]
    · exact he.mono fun _ ht => congrArg (fun y => G.sourceModel.M.chart j y i) ht.symm
  have hh := (ProjectiveModel.RegularInCharts.meromorphicCurveAt hf hc).chart 0 1
  apply hh.congr
  filter_upwards [he] with t ht
  simp [ht]

/-- Only disks eventually inside the open are tested. They need not extend
through the center inside that open. -/
theorem scalar_iff_projection_disks {f : G.sourceModel.X → ℂ}
    (ha : ∀ x ∈ U, ∃ v : Vec d → ℂ, AnalyticAt ℂ v 0 ∧
      G.sourceModel.M.Near x (fun y => f y = v (projection G y - projection G x))) :
    Scalar (G.sourceModel.openPart ho) (f ∘ Subtype.val) ↔
    ∀ b : ℂ → G.sourceModel.X, (∀ᶠ t in 𝓝[≠] (0 : ℂ), G.sourceModel.M.HolomorphicCurveAt b t) →
      G.sourceModel.M.MeromorphicCurveAt b 0 → (∀ᶠ t in 𝓝[≠] (0 : ℂ), b t ∈ U) →
      MeromorphicAt (f ∘ b) 0 := by
  refine ⟨fun hf _ _ hm hu => mero_on_open G ho hf hm hu, fun hd => ?_⟩
  let D := G.sourceModel.openPart ho
  have hr := (G.sourceModel.M.sameCoordinates_restrictOpen ho).regular
  have h : ∀ z : D.X, D.M.GermAnalytic (f ∘ Subtype.val) z := by
    intro z
    obtain ⟨v, hv, he⟩ := ha z.val z.property
    obtain ⟨j, hj, w, hw, he'⟩ := projection_germ G z.val hv
    exact ⟨j, hj, w, hw, hr.preimage_near ((he.and he').mono fun y hy => hy.1.trans hy.2)⟩
  refine ProjectiveModel.regular_of_analytic_graph D.smooth h (ProjectiveModel.isClosed_scalarGraph h ?_)
  intro b hb hm
  exact hd (Subtype.val ∘ b) (ProjectiveModel.eventually_mem_unitDisk.mono fun t ht =>
    hr.holomorphicCurveAt (hb t ht)) (hr.meromorphicCurveAt hm) (.of_forall fun t => (b t).property)

end
end ZilberPink.Coordinates.HorizontalDimension
