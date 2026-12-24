import ZilberPink.CompactCounts.Preparation
import ZilberPink.ComplexGerms
import ZilberPink.VerticalPolynomial

/-!
# Local analytic parametrizations of the fibers of a family

At points of a sample, use analytic sections of a common linear
projection. On these sections every analytic observable is a linear
combination of a fixed finite list of weights. The coefficients are
analytic in the free variables and auxiliary parameters that depend
only on the original parameter.
-/

namespace ZilberPink.Coordinates.Weierstrass
open Set Filter
open scoped Topology
noncomputable section

variable {I : Type} {p n : ℕ}

structure Sheets (l : Filter I) (a : I → Vec p) (x : I → Vec n)
    (S : Set (Vec p × Vec n)) where
  d : ℕ
  k : ℕ
  N : ℕ
  param : Vec p → Vec k
  center : Tendsto (param ∘ a) l (𝓝 0)
  free : Vec n →L[ℂ] Vec d
  weight : Vec n → Vec N
  cont : Continuous weight
  path : I → Vec d → Vec n
  lift : ∀ᶠ i in l, AnalyticAt ℂ (path i) (free (x i)) ∧ path i (free (x i)) = x i ∧
    ∀ᶠ u in 𝓝 (free (x i)), free (path i u) = u ∧ (a i, path i u) ∈ S
  expand : ∀ (f : Vec p × Vec n → ℂ), AnalyticAt ℂ f 0 →
    ∃ g : Vec k × Vec d → Vec N, AnalyticAt ℂ g 0 ∧
      ∀ᶠ i in l, ∀ᶠ u in 𝓝 (free (x i)),
        f (a i, path i u) = ∑ j, weight (path i u) j * g (param (a i), u) j

namespace Sheets

variable {l : Filter I} {a : I → Vec p} {x : I → Vec n} {S : Set (Vec p × Vec n)}

theorem of_open (ha : Tendsto a l (𝓝 0)) (h : ∀ᶠ i in l, ∀ᶠ t in 𝓝 (x i), (a i, t) ∈ S) :
    Nonempty (Sheets l a x S) := by
  refine ⟨⟨n,p,1,id,ha,ContinuousLinearMap.id ℂ _,fun _ _ => 1,continuous_const,fun _ => id,?_,?_⟩⟩
  · exact h.mono fun _ hi => ⟨analyticAt_id, rfl, hi.mono fun _ ht => ⟨rfl,ht⟩⟩
  intro f hf
  exact ⟨fun z _ => f z, analyticAt_pi_iff.mpr fun _ => hf,
    .of_forall fun _ => .of_forall fun _ => by simp⟩

theorem under {q : ℕ} (α : Vec p → Vec q) (π : Vec q →L[ℂ] Vec p)
    (he : ∀ y, π (α y) = y)
    (T : Sheets l (α ∘ a) x {z | (π z.1, z.2) ∈ S}) : Nonempty (Sheets l a x S) := by
  refine ⟨⟨T.d,T.k,T.N,T.param ∘ α,T.center,T.free,T.weight,T.cont,T.path,?_,?_⟩⟩
  · simpa only [Function.comp_apply, mem_setOf_eq, he] using T.lift
  intro f hf
  have hg : AnalyticAt ℂ (fun z : Vec q × Vec n => f (π z.1,z.2)) 0 :=
    hf.comp_of_eq (((π.analyticAt _).comp analyticAt_fst).prod analyticAt_snd) (by simp)
  obtain ⟨g,hg,h⟩ := T.expand _ hg
  exact ⟨g,hg,by simpa only [Function.comp_apply, he] using h⟩

theorem eventual {E : Type*} [TopologicalSpace E] {u : I → E} {l : Filter I} {e : E}
    (h : Tendsto u l (𝓝 e)) {P : E → Prop} (hp : ∀ᶠ z in 𝓝 e, P z) :
    ∀ᶠ i in l, ∀ᶠ z in 𝓝 (u i), P z :=
  h.eventually hp.eventually_nhds

end Sheets

end
end ZilberPink.Coordinates.Weierstrass

/-! ## Weierstrass preparation with parameters in a finite-dimensional space -/

namespace ZilberPink.Coordinates.Weierstrass
open Filter Module Set
open scoped Topology
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {m : ℕ} {f : E × ℂ → ℂ}

theorem prepare_over (hf : AnalyticAt ℂ f 0)
    (hn : analyticOrderAt (fun z : ℂ => f (0,z)) 0 ≠ ⊤) :
    ∃ (m : ℕ) (c : E → Vec m), AnalyticAt ℂ c 0 ∧ c 0 = 0 ∧
      ∀ᶠ u in 𝓝 0, (f u = 0 ↔ monic (c u.1) u.2 = 0) := by
  let e := (finBasis ℂ E).equivFun.toContinuousLinearEquiv
  let g := fun u : Vec (finrank ℂ E) × ℂ => f (e.symm u.1, u.2)
  have hg : AnalyticAt ℂ g (0,0) :=
    hf.comp_of_eq (((e.symm.toContinuousLinearMap.analyticAt _).comp analyticAt_fst).prod analyticAt_snd)
      (by simp)
  obtain ⟨m,c,hc,h₀,h⟩ := prepare_at hg (by simpa only [g,map_zero,zero_add] using hn)
  refine ⟨m,c ∘ e,hc.comp_of_eq (e.toContinuousLinearMap.analyticAt _) e.map_zero,by simp [h₀],?_⟩
  have ht : Tendsto (fun u : E × ℂ => (e u.1,u.2)) (𝓝 0) (𝓝 (0,0)) := by
    simpa using ((e.continuous.comp continuous_fst).prodMk continuous_snd).tendsto (0 : E × ℂ)
  simpa only [g,Function.comp_apply,ContinuousLinearEquiv.symm_apply_apply,sub_zero,Prod.mk.eta] using ht.eventually h

theorem remainder_over {c : E → Vec m} (hc : AnalyticAt ℂ c 0) (h₀ : c 0 = 0)
    (hf : AnalyticAt ℂ f 0) :
    ∃ R : E → Vec m, AnalyticAt ℂ R 0 ∧
      ∀ᶠ y in 𝓝 0, ∀ z, monic (c y) z = 0 → f (y,z) = lower (R y) z := by
  let e := (finBasis ℂ E).equivFun.toContinuousLinearEquiv
  let g := fun u : Vec (finrank ℂ E) × ℂ => f (e.symm u.1, u.2)
  have hg : AnalyticAt ℂ g (0,0) :=
    hf.comp_of_eq (((e.symm.toContinuousLinearMap.analyticAt _).comp analyticAt_fst).prod analyticAt_snd)
      (by simp)
  have ha : AnalyticAt ℂ (c ∘ e.symm) 0 := hc.comp_of_eq (e.symm.toContinuousLinearMap.analyticAt _) e.symm.map_zero
  obtain ⟨R,hR,h⟩ := remainder_at ha (by simp [h₀]) hg
  refine ⟨R ∘ e,hR.comp_of_eq (e.toContinuousLinearMap.analyticAt _) e.map_zero,?_⟩
  have ht : Tendsto e (𝓝 0) (𝓝 0) := by simpa using e.continuous.tendsto 0
  simpa only [Function.comp_apply,g,ContinuousLinearEquiv.symm_apply_apply,zero_add] using ht.eventually h

variable {p n : ℕ}

def scaleAxis (e : (Vec n × ℂ) ≃L[ℂ] Vec (n+1)) (y : (Vec p × Vec n) × ℂ) :=
  (y.1.1, e (y.1.2,y.2))

theorem analytic_axis {h : Vec p × Vec (n+1) → ℂ} (hh : AnalyticAt ℂ h 0)
    (e : (Vec n × ℂ) ≃L[ℂ] Vec (n+1)) : AnalyticAt ℂ (h ∘ scaleAxis e) 0 := by
  have ha : AnalyticAt ℂ (scaleAxis (p := p) e) 0 :=
    (analyticAt_fst.comp analyticAt_fst).prod ((e.toContinuousLinearMap.analyticAt _).comp
      ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd))
  exact hh.comp_of_eq ha (by simp [scaleAxis, Prod.mk_zero_zero])

theorem prepare_axis {h : Vec p × Vec (n+1) → ℂ} (hh : AnalyticAt ℂ h 0)
    (hne : ¬ ∀ᶠ t in 𝓝 0, h (0,t) = 0) :
    ∃ (e : (Vec n × ℂ) ≃L[ℂ] Vec (n+1)) (m : ℕ) (c : Vec p × Vec n → Vec m),
      AnalyticAt ℂ c 0 ∧ c 0 = 0 ∧
      ∀ᶠ y in 𝓝 0, (h (scaleAxis e y) = 0 ↔ monic (c y.1) y.2 = 0) := by
  have h₀ : AnalyticAt ℂ (fun t => h (0,t)) 0 := hh.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  obtain ⟨r,hr,ha⟩ := Metric.mem_nhds_iff.mp h₀.eventually_analyticAt
  obtain ⟨y,hy,hy'⟩ := ((not_eventually.mp hne).and_eventually (Metric.ball_mem_nhds _ hr)).exists
  obtain ⟨e,he⟩ := exists_finite_order_coordinates (f := fun t => h (0,t))
    Metric.isOpen_ball (convex_ball _ _).isPreconnected ha ⟨y,hy',hy⟩
  refine ⟨e, prepare_over (analytic_axis hh e) ?_⟩
  change analyticOrderAt (fun z => h (0,e (0,z))) 0 ≠ ⊤
  simpa only [zero_add] using (he 0 (Metric.mem_ball_self hr)).ne

end
end ZilberPink.Coordinates.Weierstrass

/-! ## Lifting parametrizations through a monic equation -/

namespace ZilberPink.Coordinates.Weierstrass.Sheets
open Filter Set
open scoped Topology
noncomputable section
variable {I : Type} {l : Filter I} {p n m : ℕ} {a : I → Vec p} {x : I → Vec n} {z : I → ℂ}
  {S : Set (Vec p × Vec (n+1))} {U : Set (Vec p × Vec n)}
  {c : Vec p × Vec n → Vec m}

private theorem choose_eventual {J : Type} [Nonempty J] {P : I → J → Prop}
    (h : ∀ᶠ i in l, ∃ j, P i j) : ∃ f : I → J, ∀ᶠ i in l, P i (f i) :=
  ⟨fun i => Classical.epsilon (P i), h.mono fun _ hi => Classical.epsilon_spec hi⟩

private theorem formula {k : ℕ} (b : Vec k) (g : Fin m → Vec k) (z : ℂ) :
    lower (fun i => ∑ j, b j * g i j) z =
      ∑ l : Fin (m*k), (b (finProdFinEquiv.symm l).2 * z^(finProdFinEquiv.symm l).1.val) *
        g (finProdFinEquiv.symm l).1 (finProdFinEquiv.symm l).2 := by
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply, lower, Finset.sum_mul, mul_right_comm]

theorem lift_monic (ha : Tendsto a l (𝓝 0)) (hx : Tendsto x l (𝓝 0))
    (hc : AnalyticAt ℂ c 0) (h₀ : c 0 = 0) (T : Sheets l a x U)
    (e : (Vec n × ℂ) ≃L[ℂ] Vec (n+1))
    (h : ∀ᶠ i in l, ∃ g : Vec p × Vec n → ℂ, AnalyticAt ℂ g (a i,x i) ∧ g (a i,x i) = z i ∧
      ∀ᶠ y in 𝓝 (a i,x i), y ∈ U → monic (c y) (g y) = 0 ∧ scaleAxis e (y,g y) ∈ S) :
    Nonempty (Sheets l a (fun i => e (x i,z i)) S) := by
  classical
  let v := fun i u => (a i, T.path i u)
  let t := fun i => T.free (x i)
  have hl : ∀ᶠ i in l, ∃ k : Vec T.d → ℂ, AnalyticAt ℂ k (t i) ∧ k (t i) = z i ∧
      ∀ᶠ u in 𝓝 (t i), monic (c (v i u)) (k u) = 0 ∧ scaleAxis e (v i u,k u) ∈ S := by
    filter_upwards [h,T.lift] with i hi ht
    obtain ⟨g,hg,he,hg'⟩ := hi
    have hv : AnalyticAt ℂ (v i) (t i) := analyticAt_const.prod ht.1
    have hv' : v i (t i) = (a i,x i) := congrArg (Prod.mk (a i)) ht.2.1
    refine ⟨g ∘ v i,hg.comp_of_eq hv hv',by rw [Function.comp_apply,hv',he],?_⟩
    rw [← hv'] at hg'
    filter_upwards [hv.continuousAt.tendsto.eventually hg', ht.2.2] with u hu hv
    exact hu hv.2
  obtain ⟨k, hk⟩ := choose_eventual hl
  let path := fun i u => e (T.path i u,k i u)
  let free := (T.free.comp (ContinuousLinearMap.fst ℂ (Vec n) ℂ)).comp e.symm.toContinuousLinearMap
  let weight : Vec (n+1) → Vec (m*T.N) := fun y j =>
    T.weight (e.symm y).1 (finProdFinEquiv.symm j).2 * (e.symm y).2 ^ (finProdFinEquiv.symm j).1.val
  have hb : Continuous weight := continuous_pi fun j =>
    ((continuous_apply _).comp (T.cont.comp (continuous_fst.comp e.symm.continuous))).mul
      ((continuous_snd.comp e.symm.continuous).pow _)
  have he (y : Vec n) (w : ℂ) : free (e (y,w)) = T.free y := by simp [free]
  refine ⟨⟨T.d,T.k,m*T.N,T.param,T.center,free,weight,hb,path,?_,?_⟩⟩
  · filter_upwards [T.lift,hk] with i hT hk
    rw [he]
    refine ⟨(e.toContinuousLinearMap.analyticAt _).comp (hT.1.prod hk.1), ?_,?_⟩
    · exact congrArg e (Prod.ext hT.2.1 hk.2.1)
    filter_upwards [hT.2.2,hk.2.2] with u hu hw
    exact ⟨(he _ _).trans hu.1,hw.2⟩
  intro f hf
  obtain ⟨R,hR,hrem⟩ := remainder_over hc h₀ (analytic_axis hf e)
  choose g hg hg' using fun j => T.expand _ (analyticAt_pi_iff.mp hR j)
  let w : Vec T.k × Vec T.d → Vec (m*T.N) :=
    fun u j => g (finProdFinEquiv.symm j).1 u (finProdFinEquiv.symm j).2
  refine ⟨w,analyticAt_pi_iff.mpr fun j => analyticAt_pi_iff.mp (hg _) _,?_⟩
  filter_upwards [T.lift,hk,eventually_all.mpr hg',eventual (ha.prodMk_nhds hx) hrem] with i hT hk hg hr
  have hv : Tendsto (v i) (𝓝 (t i)) (𝓝 (a i,x i)) :=
    tendsto_const_nhds.prodMk_nhds (hT.2.1 ▸ hT.1.continuousAt.tendsto)
  rw [he]
  filter_upwards [hk.2.2, eventually_all.mpr hg, hv.eventually hr] with u hu hg hr
  have he' : R (v i u) = fun j => ∑ l, T.weight (T.path i u) l * g j (T.param (a i),u) l :=
    funext hg
  change (f ∘ scaleAxis e) (v i u,k i u) = _
  rw [hr _ hu.1,he',formula]
  simp only [weight, path, w, ContinuousLinearEquiv.symm_apply_apply]

end
end ZilberPink.Coordinates.Weierstrass.Sheets

/-! ## Eliminating a fiber coordinate -/

namespace ZilberPink.Coordinates.Weierstrass
open Filter Set ComplexGerms
open scoped Topology
noncomputable section

def HasSheets (n : ℕ) : Prop :=
  ∀ {I : Type} {p : ℕ} (L : Ultrafilter I) (a : I → Vec p) (x : I → Vec n),
    Tendsto a L (𝓝 0) → Tendsto x L (𝓝 0) → ∀ {S : Set (Vec p × Vec n)}, ZerosAt S 0 →
      (∀ᶠ i in (L : Filter I), (a i,x i) ∈ S) → Nonempty (Sheets L a x S)

theorem eliminate {I : Type} {p n : ℕ} (ih : HasSheets n)
    {L : Ultrafilter I} {a : I → Vec p} {x : I → Vec (n+1)}
    (ha : Tendsto a L (𝓝 0)) (hx : Tendsto x L (𝓝 0))
    {S : Set (Vec p × Vec (n+1))} (hS : ZerosAt S 0) (hs : ∀ᶠ i in (L : Filter I), (a i,x i) ∈ S)
    {f : Vec p × Vec (n+1) → ℂ} (hf : AnalyticAt ℂ f 0)
    (hv : ∀ᶠ i in (L : Filter I), f (a i,x i) = 0) (hn : ¬ ∀ᶠ u in 𝓝 0, f (0,u) = 0) :
    Nonempty (Sheets L a x S) := by
  classical
  obtain ⟨e,m,c,hc,h₀,hprep⟩ := prepare_axis hf hn
  let y := fun i => (e.symm (x i)).1
  let z := fun i => (e.symm (x i)).2
  let w := fun i => (a i,y i)
  have he (i) : e (y i,z i) = x i := e.apply_symm_apply _
  have he' (i) : scaleAxis e (w i,z i) = (a i,x i) := congrArg (Prod.mk (a i)) (he i)
  have heq : Tendsto (e.symm ∘ x) L (𝓝 (0,0)) := by
    simpa only [map_zero,Prod.mk_zero_zero] using (e.symm.continuous.tendsto 0).comp hx
  have hy : Tendsto y L (𝓝 0) := (continuous_fst.tendsto _).comp heq
  have hz : Tendsto z L (𝓝 0) := (continuous_snd.tendsto _).comp heq
  have hw : Tendsto w L (𝓝 0) := ha.prodMk_nhds hy
  have hp : ∀ᶠ i in (L : Filter I), monic (c (w i)) (z i) = 0 := by
    filter_upwards [(hw.prodMk_nhds hz).eventually hprep, hv] with i hd hv
    exact hd.mp (by rw [he']; exact hv)
  obtain ⟨E,hE,hS⟩ := hS
  choose v ha' hv' using fun j : E => remainder_over hc h₀ (analytic_axis (hE j j.property) e)
  have h' : ∀ᶠ i in (L : Filter I),
      monic (c (w i)) (z i) = 0 ∧ ∀ j, lower (v j (w i)) (z i) = 0 := by
    filter_upwards [hp,hs,(ha.prodMk_nhds hx).eventually hS,hw.eventually (eventually_all.mpr hv')]
      with i hp hs hE hv
    refine ⟨hp,fun j => ?_⟩
    rw [← hv j _ hp, Function.comp_apply, he']
    exact hE.mp hs j.val j.property
  obtain ⟨D,hD,hl⟩ := branch_lift hc ha' hw h'
  obtain ⟨T⟩ := ih L a y ha hy hD (hl.mono fun _ h => h.1)
  rw [← funext he]
  apply Sheets.lift_monic ha hy hc h₀ T e
  filter_upwards [hl,Sheets.eventual hw (eventually_all.mpr hv'),Sheets.eventual (ha.prodMk_nhds hx) hS]
    with i hi hv hs
  obtain ⟨g,hg,hg₀,hh⟩ := hi.2
  refine ⟨g,hg,hg₀,?_⟩
  let b := fun v => scaleAxis e (v,g v)
  have hb : ContinuousAt b (w i) := continuousAt_fst.prodMk
    (e.continuous.continuousAt.comp (continuousAt_snd.prodMk hg.continuousAt))
  have he₀ : b (w i) = (a i,x i) := by simp only [b,hg₀,he']
  rw [← he₀] at hs
  filter_upwards [hh, hv, hb.tendsto.eventually hs] with u hu he hS hD
  obtain ⟨hr,ht⟩ := hu hD
  refine ⟨hr,hS.mpr fun t h => ?_⟩
  exact (he ⟨t,h⟩ _ hr).trans (ht ⟨t,h⟩)

end
end ZilberPink.Coordinates.Weierstrass

/-!
## Uniform analytic parametrization along a convergent sample

An equation can vanish identically on the central fiber. Normalizing
by finitely many jets puts it on an enlarged parameter space, with
a nonzero germ in the spatial variables at the new center.
-/

namespace ZilberPink.Coordinates.Weierstrass
open Filter Set ComplexGerms
open scoped Topology
noncomputable section

private def projLeft (p k : ℕ) : Vec (p+k) →L[ℂ] Vec p :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => x ∘ Fin.castAdd k
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private theorem tendsto_append {I : Type} {l : Filter I} {p k : ℕ}
    {a : I → Vec p} {b : I → Vec k} (ha : Tendsto a l (𝓝 0)) (hb : Tendsto b l (𝓝 0)) :
    Tendsto (fun i => Fin.append (a i) (b i)) l (𝓝 0) := by
  apply tendsto_pi_nhds.mpr
  intro j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simpa only [Fin.append_left,Pi.zero_apply] using tendsto_pi_nhds.mp ha i
  · simpa only [Fin.append_right,Pi.zero_apply] using tendsto_pi_nhds.mp hb i

theorem hasSheets (n : ℕ) : HasSheets n := by
  induction n with
  | zero =>
    intro I p L a x ha _ S _ hs
    exact Sheets.of_open ha (hs.mono fun i hi => .of_forall fun u => Subsingleton.elim (x i) u ▸ hi)
  | succ n ih =>
    intro I p L a x ha hx S hS hs
    let F := L.map a
    have ht : Tendsto (fun i => (a i,x i)) L ((F : Filter (Vec p)) ×ˢ 𝓝 0) :=
      (show Tendsto a L F from le_rfl).prodMk hx
    obtain ⟨E,hE,hZ⟩ := show ZerosAt S 0 from hS
    by_cases he : ∀ f ∈ E, ∀ᶠ y in (F : Filter (Vec p)) ×ˢ 𝓝 (0 : Vec (n+1)), f y = 0
    · obtain ⟨U,hU,W,hW,h⟩ := mem_prod_iff.mp ((eventually_all_finset E).mpr he)
      apply Sheets.of_open ha
      have hU' : ∀ᶠ i in (L : Filter I), a i ∈ U := hU
      filter_upwards [hU', Sheets.eventual hx hW, Sheets.eventual (ha.prodMk_nhds hx) hZ] with i hU hW hZ
      filter_upwards [hW, (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hZ] with u hu hz
      exact hz.mpr (h (show (a i,u) ∈ U ×ˢ W from ⟨hU,hu⟩))
    obtain ⟨f,hf⟩ := not_forall.mp he
    obtain ⟨hf,hne⟩ := Classical.not_imp.mp hf
    obtain ⟨d,b,g,hb,hg,hu,he⟩ := (normalize_fiber (F := F) (hE f hf) ha).resolve_left hne
    let α := fun y => Fin.append y (b y)
    let π := projLeft p d
    have heq (y) : π (α y) = y := funext fun j => Fin.append_left ..
    have hn : Tendsto (α ∘ a) L (𝓝 0) := tendsto_append ha (hb.comp (show Tendsto a L F from le_rfl))
    let D := {u : Vec (p+d) × Vec (n+1) | (π u.1,u.2) ∈ S}
    have hD : ZerosAt D 0 := hS.preimage (((π.analyticAt _).comp analyticAt_fst).prod analyticAt_snd) (by simp)
    have hd : ∀ᶠ i in (L : Filter I), (α (a i),x i) ∈ D := by simpa only [D,mem_setOf_eq,heq] using hs
    have hv : ∀ᶠ i in (L : Filter I), g (α (a i),x i) = 0 := by
      filter_upwards [ht.eventually he, hs, (ha.prodMk_nhds hx).eventually hZ] with i he hs hZ
      exact he.mp (hZ.mp hs f hf)
    obtain ⟨T⟩ := eliminate ih hn hx hD hd hg hv hu
    exact Sheets.under α π heq T

end
end ZilberPink.Coordinates.Weierstrass
