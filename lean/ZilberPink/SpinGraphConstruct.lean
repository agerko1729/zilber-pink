import ZilberPink.SpinGraphOrient
import ZilberPink.SpinGraphTransfer
import ZilberPink.SmoothPeriod
import ZilberPink.PeriodZero
import ZilberPink.ModularDescentScalar
import ZilberPink.SpinGraphBranch
import ZilberPink.SpinGraphAxis
import ZilberPink.SpinGraphPlane
import ZilberPink.SpinGraphCover
import ZilberPink.BelyiCriterion
import ZilberPink.MKAdjoint

/-!
# A local algebraic branch for the flat systems
-/

/-!
## The relation of flat solution columns on a conic
-/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Coordinates Set Function
noncomputable section

open AffineLine Filter PlaneVariation
open scoped Topology Matrix.Norms.Frobenius

variable {P : Finset ℂ} {U : UpperCharts (model P)} {B : ℂ → Mat 2}
    {S : Realization U.variation B}

theorem elliptic_ratio (h : FlatForm.Adapted S (fun _ => 1)) (b : Space P) :
    ∀ᶠ t in 𝓝 (coord b), line P t ∈ U.patch b ∧ ((S.C b t)⁻¹) 1 0 ≠ 0 ∧
      tau (S.C b t) = U.value b (line P t) := by
  filter_upwards [h.flat_steps b,S.equation_near b] with t ht hd
  let F := (S.C b t)⁻¹
  have h₁ : F.col 0 ∈ step U.variation.label (U.variation.H b (line P t)) 1 := by
    rw [←ht.2,FlatForm.flat,mul_one]
    exact column_mem_step U.variation.label F 0
  have he : F 0 0 = U.value b (line P t) * F 1 0 := (U.step_variation _ _ _).mp h₁
  have hn : F 1 0 ≠ 0 := by
    intro hh
    have hf : F.det ≠ 0 := by
      rw [show F = (S.C b t)⁻¹ from rfl,det_nonsing_inv,Ring.inverse_eq_inv]
      exact inv_ne_zero hd.1
    exact hf (by rw [det_fin_two,he,hh];ring)
  exact ⟨ht.1,hn,(div_eq_iff hn).mpr he⟩

variable {V : Variation (model P) 3} {A : ℂ → Mat 3}
    (C : Realization V A) (i : Space P) (j : Fin 3) (e : RationalChange 3)

theorem related_ray {t : ℂ} (ht : (C.C i t).det ≠ 0) (h : Conic (ray C i j e t))
    {H : Mat 2} (hd : (H⁻¹) 1 0 ≠ 0) (hs : tau H = raySlope C i j e t) :
    Related j (C.C i t * e.v) H := by
  let G := C.C i t * e.v
  have hi : G.mulVec (ray C i j e t) = (1 : Mat 3).col j := by
    rw [ray,mulVec_mulVec,show G = C.C i t * e.v from rfl,mul_assoc,e.vl,mul_one]
    change (C.C i t * (C.C i t)⁻¹).col j = _
    rw [mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ht)]
  have ha : (sym H⁻¹).col 0 = ((H⁻¹) 1 0)^2 • axis (tau H) := by
    funext k
    fin_cases k <;> simp [sym,col,axis,tau] <;> field_simp
  intro k hk
  have hc : G.mulVec (axis (raySlope C i j e t)) k = 0 := by
    rw [h.axis,mulVec_smul] at hi
    have hr := congrFun hi k
    have hz : (1 : Mat 3).col j k = 0 := by simp [col,hk]
    rw [hz,Pi.smul_apply,smul_eq_mul] at hr
    exact (mul_eq_zero.mp hr).resolve_left h.2.1
  change G.mulVec ((sym H⁻¹).col 0) k = 0
  rw [ha,hs,mulVec_smul,Pi.smul_apply,hc,smul_zero]

end
end ZilberPink.Fuchsian.SpinSquare

/-!
## A stationary highest ray forces stationary Hodge flags
-/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Coordinates Set Function
noncomputable section

open AffineLine Filter
open scoped Topology

theorem SplitForm.step_eq {a : Fin 3 → ℤ} {Q : Square 3 ℚ} {B C : Mat 3}
    {e : RationalChange 3} (h : SplitForm (e.pushPairing Q))
    (hB : Polarized 0 a Q B) (hC : Polarized 0 a Q C) (hs : Shape a)
    {τ : ℂ} (ht : 0 < τ.im) (hb : axis τ ∈ piece a (e.l*B) 1) (hc : axis τ ∈ piece a (e.l*C) 1)
    (p : ℤ) : step a B p = step a C p := by
  have he (z : ℂ) (hz : z ≠ 0) : torusOperator 0 a B z = torusOperator 0 a C z :=
    ((embedding e).induced_eq (h.intertwines hB hs ht hb hz)).symm.trans
      ((embedding e).induced_eq (h.intertwines hC hs ht hc hz))
  have hh (q : ℤ) : piece a B q = piece a C q := by
    ext v
    rw [weightZero_piece_iff hB.basis,weightZero_piece_iff hC.basis]
    exact forall_congr' fun z => forall_congr' fun hz => by rw [he z hz]
  have hi (S : Set (Vec 3)) : (1 : RationalChange 3).l.mulVec '' S = S := by
    rw [RationalChange.one_l,show (1 : Mat 3).mulVec = id from funext one_mulVec,image_id]
  exact (hi _).symm.trans ((1 : RationalChange 3).step_image hB.basis hC.basis (fun q => (hi _).trans (hh q)) p)

variable {P : Finset ℂ} {V : Variation (model P) 3}

theorem not_fixed {i : Space P} (hw : V.weight = 0) (hs : Shape V.label) (hp : 0 < V.data.p (whole (Space P)))
    {e : RationalChange 3} (he : SplitForm (e.pushPairing (V.Q i))) {τ : ℂ} (ht : 0 < τ.im) :
    ¬ (model P).Near i (fun u => axis τ ∈ piece V.label (e.l * V.H i u) 1) := by
  intro h
  apply hp.not_ge
  apply (V.periodBoundGerm_iff_smooth (smooth P) (Y:=whole (Space P)) (x:=i) (mem_univ _) 0).mp
  have hn := (V.openPatch _ _ (V.covers i)).and h
  refine hn.near.mono fun y hy _ => ?_
  obtain ⟨L⟩ := (smooth P).2.exists_local_plot y
  have hh := L.plot.eventually_of_near (L.center.symm ▸ hy)
  obtain ⟨B,hB⟩ := V.transversality i _ L.g L.plot (hh.mono fun _ hu => hu.1)
  apply (V.periodBoundAt_iff_local_rank (Y:=whole (Space P)) L hy.self.1 hB).mpr
  have hf : ∀ᶠ t in 𝓝 0, ∀ p, step V.label (B t) p = step V.label (B 0) p := by
    filter_upwards [hh,hB.flags] with t hu hv p
    have hb := V.polarized _ _ hu.1
    have hc := V.polarized _ _ hh.self_of_nhds.1
    rw [hw] at hb hc
    exact (hv.2 p).trans ((he.step_eq hb hc hs ht hu.2 hh.self_of_nhds.2 p).trans
      (hB.flags.self_of_nhds.2 p).symm)
  have hz := hB.flags.self_of_nhds.1
  have hr : flagRank V.label B = 0 :=
    (flagRank_eq_zero_iff hz).mpr (eq_univ_of_forall (tangent_of_fixed_flag _ _ hB.analytic hz hf))
  rw [hr,Nat.cast_zero]

end
end ZilberPink.Fuchsian.SpinSquare

/-!
## A nonstationary Legendre coordinate for a split ternary variation
-/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Coordinates Set Function
noncomputable section

open AffineLine Filter PlaneVariation Legendre
open scoped Topology

variable {P : Finset ℂ} {V : Variation (model P) 3} {A : ℂ → Mat 3}
    {C : Realization V A} {i : Space P} {j : Fin 3} {e : RationalChange 3}

theorem exists_parameter (h : FlatForm.Adapted C (fun _ => 1)) (hw : V.weight = 0)
    (hs : Shape V.label) (hj : V.label j = 1) (he : SplitForm (e.pushPairing (V.Q i))) :
    ∃ (f : ℂ → ℂ) (b : Space twice) (g : RationalChange 3),
      AnalyticAt ℂ f (coord i) ∧ f (coord i) = coord b ∧ SplitForm (g.pushPairing (V.Q i)) ∧
        ∀ᶠ t in 𝓝 (coord i), f t ∉ twice ∧
          raySlope C i j g t = usual.charts.value b (line twice (f t)) := by
  have hv := (conic_ray C i j e h hw hs hj he).self_of_nhds.2.1
  obtain ⟨u,hu,ht⟩ := exists_upper C i j he hv
  have hh := conic_ray C i j u h hw hs hj hu
  have ha : AnalyticAt ℂ (raySlope C i j u) (coord i) :=
    (analytic_ray C i j u 1).div (analytic_ray C i j u 2) hh.self_of_nhds.2.1.2.1
  obtain ⟨T,l,f,hf,hl,hr,hv'⟩ := ModularDescent.local_parameter ha ht
  have hz : f (coord i) ∉ twice := by simpa [twice] using ModularDescent.avoids hl
  let b := AffineLine.of (f (coord i)) hz
  refine ⟨f,b,squareChange (CM.modularChange T)*u,hf,rfl,hu.squareChange _,?_⟩
  filter_upwards [hh,hv',hf.continuousAt.eventually (twice.finite_toSet.isClosed.isOpen_compl.mem_nhds hz),
    (Complex.continuous_im.continuousAt.comp ha.continuousAt).eventually_const_lt ht] with t h₁ h₂ h₃ h₄
  refine ⟨h₃,?_⟩
  rw [ray_modular C i j T h₁.2.1 h₄,h₂.1,hr]
  change _ = (Patch.pick (coord b - 0)).value (coord (line twice (f t)) - 0)
  rw [coord_line h₃,sub_zero,sub_zero];rfl

theorem frequently_moving (h : FlatForm.Adapted C (fun _ => 1)) (hw : V.weight = 0)
    (hs : Shape V.label) (hj : V.label j = 1) (he : SplitForm (e.pushPairing (V.Q i)))
    (hp : 0 < V.data.p (whole (Space P))) (ht : 0 < (raySlope C i j e (coord i)).im) :
    ∃ᶠ t in 𝓝 (coord i), deriv (raySlope C i j e) t ≠ 0 := by
  let u := raySlope C i j e
  have hh := conic_ray C i j e h hw hs hj he
  have ha : AnalyticAt ℂ u (coord i) :=
    (analytic_ray C i j e 1).div (analytic_ray C i j e 2) hh.self_of_nhds.2.1.2.1
  intro hn
  obtain ⟨r,hr,hv⟩ := Metric.mem_nhds_iff.mp (ha.eventually_analyticAt.and hn)
  have hc : ∀ᶠ t in 𝓝 (coord i), u t = u (coord i) := by
    filter_upwards [Metric.ball_mem_nhds _ hr] with t h₁
    exact Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected
      (fun v h₂ => (hv h₂).1.differentiableAt.differentiableWithinAt)
      (fun v h₂ => not_ne_iff.mp (hv h₂).2) h₁ (Metric.mem_ball_self hr)
  apply not_fixed hw hs hp he ht
  refine (near_coord (hh.and hc)).mono fun v h₁ => ?_
  have hd : raySlope C i j e (coord v) = raySlope C i j e (coord i) := h₁.2
  simpa only [hd,line_coord] using h₁.1.2.2

end
end ZilberPink.Fuchsian.SpinSquare

/-!
## Matching a moving conic with the Legendre variation
-/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Coordinates Set Function
noncomputable section

open Filter AffineLine ThreePointOptima Legendre
open scoped Topology

variable {P : Finset ℂ} {V : Variation (model P) 3}

theorem equation_of_axis (hw : V.weight = 0) (hs : Shape V.label) (hp : 0 < V.data.p (whole (Space P)))
    {i : Space P} {e : RationalChange 3} (he : SplitForm (e.pushPairing (V.Q i))) {j : Space twice}
    {x : ℂ} {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (h : ∀ᶠ t in 𝓝 0, ∃ (u : Space P) (v : Space twice), coord u = x+t ∧ coord v = f t ∧
      u ∈ V.patch i ∧ v ∈ usual.charts.patch j ∧ axis (usual.charts.value j v) ∈ piece V.label (e.l * V.H i u) 1) :
    ∃ p : Plane.Poly, p ≠ 0 ∧ ∀ᶠ t in 𝓝 0, MvPolynomial.eval ![x+t,f t] p = 0 := by
  let L : WeightedVariation (ThreePointOptima.base P).M 0 := ⟨3,V,hw⟩
  let R : WeightedVariation (ThreePointOptima.base twice).M 0 := ⟨2*2,usual.variation.endomorphisms,rfl⟩
  have hn : (1/2:ℂ) ∉ twice := by norm_num [twice]
  let b := AffineLine.of (1/2) hn
  obtain ⟨a,_,ha⟩ := (V.domain_isGreatest (whole (Space P))).1
  obtain ⟨_,_,_,hb⟩ := usual.variation.representation_endomorphisms b
  have hh : R.V.pointOrbitRank b < L.V.pointOrbitRank a :=
    ((hb.self.pointOrbitRank_le (A:=ThreePointOptima.base twice)).trans_eq (usual_orbitRank_half hn)).trans_lt
      ((hp.trans_le (V.period_le_domain _)).trans_eq ha.symm)
  obtain ⟨S,hS,hn,hm⟩ := L.countable_cover_orbitMatch R hh
  apply Plane.equation (P:=P) (Q:=twice) hS hn hf
  filter_upwards [h] with t ht
  obtain ⟨u,v,hu,hv,hi,hj,hv'⟩ := ht
  have hr : L.OrbitMatch R u v := by
    apply L.orbitMatch_marked_tensor R TensorExpr.standard (embedding e) hi hj
    intro z hz
    have hB := V.polarized i u hi
    rw [hw] at hB
    change (embedding e).Intertwines _ (torusOperator V.weight V.label (V.H i u) z)
    rw [hw]
    exact he.intertwines hB hs (usual.charts.pos j v hj) hv' hz
  exact ⟨⟨u,v⟩,hm u v hr,by simp only [Plane.coords,hu,hv]⟩

end
end ZilberPink.Fuchsian.SpinSquare

/-! ## Constructing the algebraic branch -/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Coordinates Set Function
noncomputable section

open AffineLine Filter PlaneVariation Legendre Infinitesimal
open scoped Topology Matrix.Norms.Frobenius

variable {P : Finset ℂ} {V : Variation (model P) 3} {A : ℂ → Mat 3} {B : ℂ → Mat 2}
    {C : Realization V A} {S : Realization usual.variation B} {i : Space P} {e : RationalChange 3}

theorem exists_branch (h : FlatForm.Adapted C (fun _ => 1)) (hS : FlatForm.Adapted S (fun _ => 1))
    (hw : V.weight = 0) (hs : Shape V.label) (hp : 0 < V.data.p (whole (Space P)))
    (he : SplitForm (e.pushPairing (V.Q i))) : Nonempty (Branch P twice A B) := by
  obtain ⟨j,hj⟩ := hs.top
  obtain ⟨f,b,g,hf,hb,hg,hm⟩ := exists_parameter h hw hs hj he
  let u := raySlope C i j g
  let G := fun t => C.C i t * g.v
  let H := S.C b
  have hv := conic_ray C i j g h hw hs hj hg
  have ht : 0 < (u (coord i)).im := by
    rw [show u (coord i) = _ from hm.self_of_nhds.2,hb,line_coord]
    exact usual.charts.pos b b (usual.charts.covers b)
  have hfr := frequently_moving h hw hs hj hg hp ht
  have h₁ : ∀ᶠ t in 𝓝 (coord i), (G t).det ≠ 0 ∧ LinearAt A G t := by
    filter_upwards [C.equation_near i] with t ht
    refine ⟨?_,(ht.2.mul_const _).congr_deriv (mul_assoc ..)⟩
    rw [show G t = C.C i t * g.v from rfl,det_mul]
    exact mul_ne_zero ht.1 g.reverse.det_left_ne_zero
  have h₂ : ∀ᶠ t in 𝓝 (coord b), (H t).det ≠ 0 ∧ LinearAt B H t := S.equation_near b
  have hlim : Tendsto f (𝓝 (coord i)) (𝓝 (coord b)) := hb ▸ hf.continuousAt.tendsto
  have hh : ∀ᶠ t in 𝓝 (coord i), t ∉ P ∧ f t ∉ twice ∧
      ((H (f t))⁻¹) 1 0 ≠ 0 ∧ tau (H (f t)) = u t ∧ Related j (G t) (H (f t)) ∧
      line P t ∈ V.patch i ∧ line twice (f t) ∈ usual.charts.patch b ∧
      axis (usual.charts.value b (line twice (f t))) ∈ piece V.label (g.l * V.H i (line P t)) 1 := by
    filter_upwards [P.finite_toSet.isClosed.isOpen_compl.mem_nhds (coord_notMem i),
      C.equation_near i,hm,hv,hlim.eventually (elliptic_ratio (U:=usual.charts) hS b)]
      with t hP hd ht hv hv'
    have hz := hv'.2.2.trans ht.2.symm
    refine ⟨hP,ht.1,hv'.2.1,hz,related_ray C i j g hd.1 hv.2.1 hv'.2.1 hz,hv.1,hv'.1,?_⟩
    rw [←ht.2];exact hv.2.2
  obtain ⟨x,hx,hfx,hG,hH,heq⟩ := (hfr.and_eventually (hf.eventually_analyticAt.and
    (h₁.eventually_nhds.and ((hlim.eventually h₂.eventually_nhds).and hh.eventually_nhds)))).exists
  let F := fun t => f (x+t)
  have hf₀ : F 0 = f x := congrArg f (add_zero x)
  have hF : AnalyticAt ℂ F 0 := hfx.comp_of_eq (analyticAt_const.add analyticAt_id) (add_zero x)
  have hshift := (FilteredLine.LineJet.translate x).eventually heq
  obtain ⟨p,hn,hp'⟩ := equation_of_axis hw hs hp hg (j:=b) (x:=x) hF (by
    filter_upwards [hshift] with t ht
    exact ⟨line P (x+t),line twice (f (x+t)),coord_line ht.1,coord_line ht.2.1,ht.2.2.2.2.2⟩)
  have hmove : deriv (fun t => tau (H (F t))) 0 ≠ 0 := by
    have he' : (fun t => tau (H (F t))) =ᶠ[𝓝 0] fun t => u (x+t) := hshift.mono fun _ ht => ht.2.2.2.1
    have hd := congrFun (iteratedDeriv_comp_const_add 1 u x) 0
    simp only [iteratedDeriv_one,add_zero] at hd
    rw [he'.deriv_eq,hd]
    exact hx
  have h₀ := heq.self_of_nhds
  rw [←hf₀] at hH h₀
  exact ⟨⟨x,j,G,H,F,p,h₀.1,h₀.2.1,hF,hn,hp',hG.mono (fun _ ht => ht.2),hH.mono (fun _ ht => ht.2),
    hG.self_of_nhds.1,hH.self_of_nhds.1,hshift.mono (fun _ ht => ht.2.2.2.2.1),h₀.2.2.1,hmove⟩⟩

end
end ZilberPink.Fuchsian.SpinSquare
