import ZilberPink.PeriodBounds.Jets
import ZilberPink.WeierstrassCoordinates

/-! # Directional jets in the fiber variables of an analytic family -/

namespace ZilberPink.Coordinates.Weierstrass.FiberJets
open Filter Set Wronskian
open scoped Topology
noncomputable section

variable {p n : ℕ} {f : Vec p × Vec n → ℂ} {x : Vec p} {t : Vec n}

/-- Differentiate in a list of fiber directions, keeping the parameter fixed. -/
def value (f : Vec p × Vec n → ℂ) (l : List (Vec n)) (x : Vec p) : ℂ :=
  jet 0 (fun t => f (x,t)) l 0

private theorem paired (h : AnalyticAt ℂ f (x,t)) (l : List (Vec n)) :
    jet 0 (fun s => f (x,s)) l t =
      jet 0 f (l.map (fun a => (0,a))) (x,t) := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih =>
    have he : partialD a (fun s => f (x,s)) =ᶠ[𝓝 t] fun s => partialD (0,a) f (x,s) := by
      have hc : ContinuousAt (fun s : Vec n => (x,s)) t := continuousAt_const.prodMk continuousAt_id
      filter_upwards [hc.eventually h.eventually_analyticAt] with s hs
      have hd := (hasFDerivAt_const (𝕜 := ℂ) x s).prodMk (hasFDerivAt_id s)
      change fderiv ℂ (f ∘ (fun u => (x,u))) s a = _
      rw [(hs.differentiableAt.hasFDerivAt.comp s hd).fderiv]
      rfl
    rw [List.map_cons, jet_raw, jet_raw, (jet_congr he (fun _ => .rfl) l).eq_of_nhds]
    exact ih (analytic_partial h (0,a))

theorem analytic_value (h : AnalyticAt ℂ f (x,0)) (l : List (Vec n)) :
    AnalyticAt ℂ (value f l) x := by
  let v : Vec p → Vec p × Vec n := fun y => (y,0)
  have hv : AnalyticAt ℂ v x := analyticAt_id.prod analyticAt_const
  have hj := (analytic_jet h (regular_zero _) (l.map (fun a => (0,a)))).comp_of_eq hv rfl
  exact hj.congr ((hv.continuousAt.eventually h.eventually_analyticAt).mono fun y hy => (paired hy l).symm)

theorem value_eq_zero {g : Vec n → ℂ} (h : ∀ᶠ t in 𝓝 0, g t = 0) (l : List (Vec n)) :
    jet 0 g l 0 = 0 := by
  have hz := (jet_const 0 (analyticAt_const (𝕜 := ℂ) (x := (0 : Vec n)) (v := (0 : ℂ)))
    (regular_zero _) l).eq_of_nhds
  rw [(jet_congr (ω := 0) (η := 0) h (fun _ => .rfl) l).eq_of_nhds]
  simpa only [zero_smul] using hz

/-- Vanishing for each direction word as a parameter germ gives simultaneous
vanishing on a fixed product of balls by analytic continuation. -/
theorem zero_of_values (hf : AnalyticAt ℂ f 0)
    (h : ∀ l, ∀ᶠ y in 𝓝 0, value f l y = 0) : ∀ᶠ u in 𝓝 0, f u = 0 := by
  obtain ⟨r,hr,ha⟩ := Metric.mem_nhds_iff.mp hf.eventually_analyticAt
  let U := Metric.ball (0 : Vec p) r
  let T := Metric.ball (0 : Vec n) r
  have hu : 0 ∈ U := Metric.mem_ball_self hr
  have ht : 0 ∈ T := Metric.mem_ball_self hr
  have he (y) (hy : y ∈ U) (w) (hw : w ∈ T) : AnalyticAt ℂ f (y,w) :=
    ha (mem_ball_zero_iff.mpr (max_lt (mem_ball_zero_iff.mp hy) (mem_ball_zero_iff.mp hw)))
  have hv (j) : AnalyticOnNhd ℂ (value f j) U :=
    fun y hy => analytic_value (he y hy _ ht) j
  have hval (j) (y) (hy : y ∈ U) : value f j y = 0 :=
    (hv j).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_ball _ _).isPreconnected hu (h j) hy
  have hh (y) (hy : y ∈ U) : ∀ w ∈ T, f (y,w) = 0 := by
    have haz : AnalyticOnNhd ℂ (fun s => f (y,s)) T :=
      fun w hw => (he y hy w hw).comp (analyticAt_const.prod analyticAt_id)
    have hv' : ∀ᶠ w in 𝓝 (0 : Vec n), f (y,w) = 0 :=
      near_of_jets (haz _ ht) ⊥ isClosed_singleton (fun j => hval j y hy)
    exact fun w hw => haz.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_ball _ _).isPreconnected ht hv' hw
  filter_upwards [continuous_fst.continuousAt.eventually (Metric.ball_mem_nhds 0 hr),
    continuous_snd.continuousAt.eventually (Metric.ball_mem_nhds 0 hr)] with u hu ht
  exact hh u.1 hu u.2 ht

end
end ZilberPink.Coordinates.Weierstrass.FiberJets

/-! ## Taking fiber derivatives of finite linear combinations -/

namespace ZilberPink.Coordinates.Weierstrass.FiberJets
open Filter Set Wronskian
open scoped Topology
noncomputable section

variable {m n p q : ℕ}

variable {ι : Type} [Fintype ι]

private theorem jet_sum (l : List (Vec n)) (f : ι → Vec n → ℂ)
    (ha : ∀ j, AnalyticAt ℂ (f j) 0) :
    jet 0 (fun t => ∑ j, f j t) l 0 = ∑ j, jet 0 (f j) l 0 := by
  classical
  suffices h : ∀ I : Finset ι, jet 0 (fun t => ∑ j ∈ I, f j t) l 0 =
      ∑ j ∈ I, jet 0 (f j) l 0 from h _
  intro I
  induction I using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact value_eq_zero (.of_forall fun _ => rfl) l
  | insert j I hj ih =>
    simp only [Finset.sum_insert hj]
    have hs := Finset.analyticAt_fun_sum I (fun i _ => ha i)
    change jet 0 (f j + fun t => ∑ i ∈ I, f i t) l 0 = _
    rw [(jet_add (ha j) hs (regular_zero _) l).eq_of_nhds, Pi.add_apply, ih]

theorem jet_linear {g : Vec n → ℂ} (l : List (Vec n)) (f : ι → Vec n → ℂ)
    (ha : ∀ j, AnalyticAt ℂ (f j) 0) (c : ι → ℂ)
    (he : ∀ᶠ t in 𝓝 0, g t = ∑ j, c j * f j t) :
    jet 0 g l 0 = ∑ j, c j * jet 0 (f j) l 0 := by
  rw [(jet_congr (ω := 0) (η := 0) he (fun _ => .rfl) l).eq_of_nhds]
  rw [jet_sum l (fun j t => c j * f j t) (fun j => (analyticAt_const (v := c j)).mul (ha j))]
  exact Finset.sum_congr rfl fun j _ => (jet_const (c j) (ha j) (regular_zero _) l).eq_of_nhds

theorem slices {A : Type} {F : Filter A} {R : A × Vec n → Prop}
    (h : ∀ᶠ u in F ×ˢ 𝓝 (0 : Vec n), R u) : ∀ᶠ x in F, ∀ᶠ t in 𝓝 (0 : Vec n), R (x,t) := by
  obtain ⟨V,hV,U,hU,h⟩ := mem_prod_iff.mp h
  exact mem_of_superset hV fun x hx => mem_of_superset hU fun t ht => h ⟨hx,ht⟩

theorem germ_slices {R : Vec p × Vec n → Prop} (h : ∀ᶠ u in 𝓝 0, R u) :
    ∀ᶠ x in 𝓝 (0 : Vec p), ∀ᶠ t in 𝓝 (0 : Vec n), R (x,t) := by
  apply slices
  rwa [← nhds_prod_eq]

theorem value_linear {f : Vec p × Vec n → ℂ} {a : ι → Vec p × Vec n → ℂ}
    (ha : ∀ i, AnalyticAt ℂ (a i) 0) (c : ι → Vec p → ℂ) (l : List (Vec n))
    (he : ∀ᶠ u in 𝓝 0, f u = ∑ i, c i u.1 * a i u) :
    ∀ᶠ x in 𝓝 0, value f l x = ∑ i, c i x * value (a i) l x := by
  have hA := eventually_all.mpr (fun i => (ha i).eventually_analyticAt)
  filter_upwards [germ_slices he, germ_slices hA] with x hx hax
  exact jet_linear l _ (fun i => (hax.self_of_nhds i).comp (analyticAt_const.prod analyticAt_id))
    (fun i => c i x) hx

/-- A finite collection of fiber jets generates the vector-valued germ
with the same analytic coefficients for all its components. -/
def Generated (f : Fin m → Vec p × Vec n → ℂ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (a : I → List (Vec n)) (c : I → Vec p × Vec n → ℂ),
    (∀ i, AnalyticAt ℂ (c i) 0) ∧ ∀ j, ∀ᶠ u in 𝓝 0, f j u = ∑ i, c i u * value (f j) (a i) u.1

theorem Generated.zeros {f : Fin m → Vec p × Vec n → ℂ}
    (hz : ∀ j, ∀ᶠ y in 𝓝 0, f j y = 0) : Generated f := by
  refine ⟨Fin 0, inferInstance, Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, fun j => ?_⟩
  simpa using hz j

theorem Generated.pull {f : Fin m → Vec q × Vec n → ℂ} {g : Vec p → Vec q}
    (h : Generated f) (hg : AnalyticAt ℂ g 0) (hg₀ : g 0 = 0) :
    Generated (fun j u => f j (g u.1, u.2)) := by
  let φ := fun u : Vec p × Vec n => (g u.1,u.2)
  have hφ : AnalyticAt ℂ φ 0 := (hg.comp_of_eq analyticAt_fst rfl).prod analyticAt_snd
  have h₀ : φ 0 = 0 := Prod.ext hg₀ rfl
  obtain ⟨I,hI,l,c,hc,he⟩ := h
  letI := hI
  exact ⟨I,hI,l, fun i => c i ∘ φ, fun i => (hc i).comp_of_eq hφ h₀,
    fun j => (h₀ ▸ hφ.continuousAt.tendsto).eventually (he j)⟩

theorem Generated.combine {f : Fin m → Vec p × Vec n → ℂ} (h : Generated f)
    (hf : ∀ j, AnalyticAt ℂ (f j) 0) {g : Fin q → Vec p × Vec n → ℂ}
    (c : Fin q → Fin m → Vec p → ℂ)
    (he : ∀ j, ∀ᶠ u in 𝓝 0, g j u = ∑ i, c j i u.1 * f i u) : Generated g := by
  obtain ⟨I,hI,l,a,ha,hh⟩ := h
  letI := hI
  refine ⟨I,hI,l,a,ha,fun j => ?_⟩
  have hv := eventually_all.mpr (fun i : I => value_linear hf (c j) (l i) (he j))
  have ht : Tendsto (Prod.fst : Vec p × Vec n → Vec p) (𝓝 0) (𝓝 0) := continuous_fst.continuousAt
  filter_upwards [he j, eventually_all.mpr hh, ht.eventually hv] with u hu h₁ h₂
  simp_rw [hu, h₁, h₂, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _

end
end ZilberPink.Coordinates.Weierstrass.FiberJets

/-! ## Removing an analytic combination of fiber jets -/

namespace ZilberPink.Coordinates.Weierstrass.FiberJets
open Filter Set Wronskian
open scoped Topology
noncomputable section

variable {m n p q : ℕ}

variable {I : Type} [Fintype I]
  {f g : Fin m → Vec p × Vec n → ℂ}

private theorem value_sub {a b : Vec p × Vec n → ℂ} (ha : AnalyticAt ℂ a 0) (hb : AnalyticAt ℂ b 0)
    (l : List (Vec n)) : ∀ᶠ x in 𝓝 0, value (a-b) l x = value a l x - value b l x := by
  have h := value_linear (f := a-b) (a := ![a,b]) (Fin.forall_fin_two.mpr ⟨ha,hb⟩)
    (fun j _ => (![1,-1] : Vec 2) j) l (.of_forall fun _ => by simp [Fin.sum_univ_two,sub_eq_add_neg])
  simpa [Fin.sum_univ_two,sub_eq_add_neg] using h

theorem Generated.of_residual (hg : Generated g) (hf : ∀ j, AnalyticAt ℂ (f j) 0)
    (hga : ∀ j, AnalyticAt ℂ (g j) 0)
    (l : I → List (Vec n)) (u : I → Vec p × Vec n → ℂ) (hu : ∀ i, AnalyticAt ℂ (u i) 0)
    (he : ∀ j, ∀ᶠ y in 𝓝 0, f j y - g j y = ∑ i, value (f j) (l i) y.1 * u i y) :
    Generated f := by
  obtain ⟨K,hK,b,v,hv,h⟩ := hg
  letI := hK
  let a (i : I) (y : Vec p × Vec n) := u i y - ∑ k, v k y * value (u i) (b k) y.1
  have ha (i) : AnalyticAt ℂ (a i) 0 :=
    (hu i).sub (Finset.analyticAt_fun_sum _ fun k _ =>
      (hv k).mul ((analytic_value (hu i) (b k)).comp_of_eq analyticAt_fst rfl))
  refine ⟨I ⊕ K, inferInstance, Sum.elim l b, Sum.elim a v, Sum.forall.mpr ⟨ha,hv⟩, fun j => ?_⟩
  have hl (k) : ∀ᶠ x in 𝓝 0, value (g j) (b k) x =
      value (f j) (b k) x - ∑ i, value (f j) (l i) x * value (u i) (b k) x := by
    have hi := value_linear (f := f j - g j) hu (fun i => value (f j) (l i)) (b k) (he j)
    filter_upwards [hi, value_sub (hf j) (hga j) (b k)] with x hx hsub
    exact eq_sub_iff_add_eq'.mpr ((sub_eq_iff_eq_add.mp (hsub.symm.trans hx)).symm)
  have ht : Tendsto (Prod.fst : Vec p × Vec n → Vec p) (𝓝 0) (𝓝 0) := continuous_fst.continuousAt
  filter_upwards [he j, h j, ht.eventually (eventually_all.mpr hl)] with y hy h₁ h₂
  have hh : ∑ k, ∑ i, v k y * (value (f j) (l i) y.1 * value (u i) (b k) y.1) =
      ∑ i, ∑ k, v k y * value (u i) (b k) y.1 * value (f j) (l i) y.1 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  rw [sub_eq_iff_eq_add.mp hy,h₁,Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,a,h₂,sub_mul,mul_sub,Finset.sum_sub_distrib,
    Finset.sum_mul,Finset.mul_sum,hh]
  simp_rw [mul_comm (u _ y)]
  abel

theorem Generated.of_tail {f : Fin (m+1) → Vec p × Vec n → ℂ}
    (h : Generated (fun j : Fin m => f j.succ)) (hz : ∀ᶠ y in 𝓝 0, f 0 y = 0) :
    Generated f := by
  obtain ⟨I,hI,l,c,hc,he⟩ := h
  letI := hI
  refine ⟨I,hI,l,c,hc,Fin.cases ?_ he⟩
  have ht : Tendsto (Prod.fst : Vec p × Vec n → Vec p) (𝓝 0) (𝓝 0) := continuous_fst.continuousAt
  filter_upwards [hz, ht.eventually (germ_slices hz)] with y hy he
  have hm (i : I) : value (f 0) (l i) y.1 = 0 := value_eq_zero he _
  simp only [hy, hm, mul_zero, Finset.sum_const_zero]

/-- Subtract the jet expansion of the first component from every component,
then apply induction to the residual vector of smaller length. -/
theorem generated_of_scalar
    (h : ∀ f : Vec p × Vec n → ℂ, AnalyticAt ℂ f 0 → Generated (fun _ : Fin 1 => f))
    {f : Fin m → Vec p × Vec n → ℂ} (hf : ∀ j, AnalyticAt ℂ (f j) 0) : Generated f := by
  induction m with
  | zero => exact Generated.zeros (fun i => Fin.elim0 i)
  | succ m ih =>
    obtain ⟨I,hI,l,u,hu,he⟩ := h (f 0) (hf 0)
    letI := hI
    let g (j) (y : Vec p × Vec n) := f j y - ∑ i, u i y * value (f j) (l i) y.1
    have ha (j) : AnalyticAt ℂ (g j) 0 :=
      (hf j).sub (Finset.analyticAt_fun_sum _ fun i _ =>
        (hu i).mul ((analytic_value (hf j) (l i)).comp_of_eq analyticAt_fst rfl))
    have hz : ∀ᶠ y in 𝓝 0, g 0 y = 0 := (he 0).mono fun y hy => sub_eq_zero.mpr hy
    have hg := Generated.of_tail (ih (fun j : Fin m => ha j.succ)) hz
    apply hg.of_residual hf ha l u hu
    intro j
    refine .of_forall fun y => ?_
    simp only [g, sub_sub_cancel]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _

end
end ZilberPink.Coordinates.Weierstrass.FiberJets

/-! ## Weierstrass division in one parameter variable -/

namespace ZilberPink.Coordinates.Weierstrass.FiberJets
open Filter Set Wronskian
open scoped Topology
noncomputable section

variable {m n p q : ℕ}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

private theorem divide_poly {f : E × ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    {c : E → Vec m} (hc : AnalyticAt ℂ c 0) (hc₀ : c 0 = 0) :
    ∃ (R : E → Vec m) (Q : E × ℂ → ℂ), AnalyticAt ℂ R 0 ∧ AnalyticAt ℂ Q 0 ∧
      ∀ᶠ y in 𝓝 0, f y = lower (R y.1) y.2 + monic (c y.1) y.2 * Q y := by
  let d := Module.finrank ℂ E
  let e : E ≃L[ℂ] Vec d := (Module.finBasis ℂ E).equivFun.toContinuousLinearEquiv
  let v := fun y : Vec d × ℂ => (e.symm y.1,y.2)
  have hv : AnalyticAt ℂ v 0 := ((e.symm.toContinuousLinearMap.analyticAt _).comp analyticAt_fst).prod analyticAt_snd
  have hv₀ : v 0 = 0 := Prod.ext (e.symm.map_zero) rfl
  obtain ⟨A,B,hA,hB,h⟩ := division (m := m) (hf.comp_of_eq hv hv₀)
  let a := fun x : E => (e x,c x)
  let b := fun y : E × ℂ => (a y.1,y.2)
  have ha : AnalyticAt ℂ a 0 := (e.toContinuousLinearMap.analyticAt _).prod hc
  have ha₀ : a 0 = 0 := Prod.ext e.map_zero hc₀
  have hb : AnalyticAt ℂ b 0 := (ha.comp_of_eq analyticAt_fst rfl).prod analyticAt_snd
  have hb₀ : b 0 = 0 := Prod.ext ha₀ rfl
  refine ⟨A ∘ a, B ∘ b, hA.comp_of_eq ha ha₀,hB.comp_of_eq hb hb₀,?_⟩
  filter_upwards [(hb₀ ▸ hb.continuousAt.tendsto).eventually h] with y hy
  simpa only [v,b,a,Function.comp_apply,e.symm_apply_apply,Prod.mk.eta] using hy

/-- Divide by a nonzero parameter germ. The remainder has coefficients
depending on one fewer parameter and all the original fiber variables. -/
theorem divide_parameter {f : Vec (p+1) × Vec n → ℂ} (hf : AnalyticAt ℂ f 0)
    {a : Vec (p+1) → ℂ} (ha : AnalyticAt ℂ a 0) (hne : ¬ ∀ᶠ x in 𝓝 0, a x = 0) :
    ∃ (m : ℕ) (R : Vec p × Vec n → Vec m) (Q : Vec (p+1) × Vec n → ℂ)
      (w : Vec (p+1) → Vec p) (z : Vec (p+1) → ℂ),
      AnalyticAt ℂ R 0 ∧ AnalyticAt ℂ Q 0 ∧ AnalyticAt ℂ w 0 ∧ w 0 = 0 ∧
        ∀ᶠ y in 𝓝 0, f y = lower (R (w y.1,y.2)) (z y.1) + a y.1 * Q y := by
  obtain ⟨r,hr,har⟩ := Metric.mem_nhds_iff.mp ha.eventually_analyticAt
  have hn : ∃ x ∈ Metric.ball 0 r, a x ≠ 0 := by
    by_contra! h
    exact hne (mem_of_superset (Metric.ball_mem_nhds 0 hr) h)
  obtain ⟨e,h⟩ := exists_preparation_coordinates Metric.isOpen_ball (convex_ball _ _).isPreconnected har hn
  obtain ⟨m,c,u,_,hc,hc₀,hu,hu₀,he⟩ := h 0 (Metric.mem_ball_self hr)
  let φ := fun y : (Vec p × Vec n) × ℂ => (e (y.1.1,y.2), y.1.2)
  have hφ : AnalyticAt ℂ φ 0 :=
    ((e.toContinuousLinearMap.analyticAt _).comp ((analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd)).prod
      (analyticAt_snd.comp analyticAt_fst)
  have hφ₀ : φ 0 = 0 := Prod.ext e.map_zero rfl
  obtain ⟨R,T,hR,hT,hh⟩ := divide_poly (hf.comp_of_eq hφ hφ₀)
    (c := c ∘ Prod.fst) (hc.comp_of_eq analyticAt_fst rfl) hc₀
  let v := fun y : Vec (p+1) × Vec n => e.symm y.1
  let k := fun y : Vec (p+1) × Vec n => (((v y).1,y.2),(v y).2)
  have hv : AnalyticAt ℂ v 0 := (e.symm.toContinuousLinearMap.analyticAt _).comp analyticAt_fst
  have hv₀ : v 0 = 0 := e.symm.map_zero
  have hk : AnalyticAt ℂ k 0 := ((analyticAt_fst.comp hv).prod analyticAt_snd).prod (analyticAt_snd.comp hv)
  have hk₀ : k 0 = 0 := by simp [k,hv₀]
  let w := fun y => (e.symm y).1
  have hw : AnalyticAt ℂ w 0 := analyticAt_fst.comp (e.symm.toContinuousLinearMap.analyticAt 0)
  let Q := fun y => T (k y) / u (v y)
  have hQ : AnalyticAt ℂ Q 0 :=
    (hT.comp_of_eq hk hk₀).div (hu.comp_of_eq hv hv₀) (by simpa [hv₀])
  refine ⟨m, R, Q, w, fun y => (e.symm y).2,hR,hQ,hw,by simp [w],?_⟩
  have hvt : Tendsto v (𝓝 0) (𝓝 0) := hv₀ ▸ hv.continuousAt.tendsto
  filter_upwards [(hk₀ ▸ hk.continuousAt.tendsto).eventually hh, hvt.eventually he,
    hvt.eventually (hu.continuousAt.eventually_ne hu₀)] with y hy ha hn
  have heq : φ (k y) = y := by simp [φ,k,v]
  change f (φ (k y)) = _ at hy
  rw [heq] at hy
  have ha' : a y.1 = monic (c (v y).1) (v y).2 * u (v y) := by
    simpa only [v,zero_add,e.apply_symm_apply] using ha
  rw [ha']
  unfold Q
  rw [mul_assoc, mul_div_cancel₀ _ hn]
  exact hy

end
end ZilberPink.Coordinates.Weierstrass.FiberJets

/-!
## Finite generation by fiber jets

The outer induction reduces the number of parameters by Weierstrass
division. The inner induction reduces the number of components of the
analytic vector. No upper bound on the orders of the jets is required.
-/

namespace ZilberPink.Coordinates.Weierstrass.FiberJets
open Filter Set Wronskian
open scoped Topology
noncomputable section

variable {m n p q : ℕ}

private theorem generated_unit {f : Vec p × Vec n → ℂ} (hf : AnalyticAt ℂ f 0)
    (l : List (Vec n)) (h : value f l 0 ≠ 0) : Generated (fun _ : Fin 1 => f) := by
  have ha : AnalyticAt ℂ (fun y : Vec p × Vec n => value f l y.1) 0 :=
    (analytic_value hf l).comp_of_eq analyticAt_fst rfl
  refine ⟨Unit, inferInstance, fun _ => l, fun _ y => f y / value f l y.1, fun _ => hf.div ha h, ?_⟩
  intro _
  filter_upwards [ha.continuousAt.eventually_ne h] with y hy
  simp only [Fintype.sum_unique, div_mul_cancel₀ _ hy]

theorem generated {f : Fin m → Vec p × Vec n → ℂ} (hf : ∀ i, AnalyticAt ℂ (f i) 0) :
    Generated f := by
  induction p generalizing m with
  | zero =>
    refine generated_of_scalar ?_ hf
    intro g hg
    by_cases h : ∀ l, value g l 0 = 0
    · apply Generated.zeros
      intro _
      apply zero_of_values hg
      intro l
      exact .of_forall fun x => (congrArg (value g l) (Subsingleton.elim x 0)).trans (h l)
    push Not at h
    obtain ⟨l,hl⟩ := h
    exact generated_unit hg l hl
  | succ p ih =>
    refine generated_of_scalar ?_ hf
    intro g hg
    by_cases h : ∀ l, ∀ᶠ x in 𝓝 0, value g l x = 0
    · exact Generated.zeros fun _ => zero_of_values hg h
    obtain ⟨l,hl⟩ := not_forall.mp h
    let a := value g l
    have ha : AnalyticAt ℂ a 0 := analytic_value hg l
    obtain ⟨k,R,Q,w,z,hR,hQ,hw,hw₀,he⟩ := divide_parameter hg ha hl
    let A := fun (j : Fin k) (y : Vec p × Vec n) => R y j
    have hA (j : Fin k) : AnalyticAt ℂ (A j) 0 := analyticAt_pi_iff.mp hR j
    let D := fun j (y : Vec (p+1) × Vec n) => A j (w y.1, y.2)
    have hD : Generated D := (ih hA).pull hw hw₀
    have hDa (j) : AnalyticAt ℂ (D j) 0 :=
      (hA j).comp_of_eq ((hw.comp_of_eq analyticAt_fst rfl).prod analyticAt_snd) (Prod.ext hw₀ rfl)
    let G (_ : Fin 1) (y : Vec (p+1) × Vec n) := g y - a y.1 * Q y
    have hGa (j) : AnalyticAt ℂ (G j) 0 := hg.sub ((ha.comp_of_eq analyticAt_fst rfl).mul hQ)
    have hG : Generated G := by
      apply hD.combine hDa (fun _ j x => z x ^ j.val)
      intro j
      filter_upwards [he] with y hy
      change g y - a y.1 * Q y = _
      rw [hy, add_sub_cancel_right, lower]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    apply hG.of_residual (fun _ => hg) hGa (fun _ : Unit => l) (fun _ => Q) (fun _ => hQ)
    exact fun _ => .of_forall fun _ => by simp only [G,sub_sub_cancel,Fintype.sum_unique,a]

/-- One finite list of fiber derivatives generates the vector of germs. -/
theorem finite_generation {f : Fin m → Vec p × Vec n → ℂ} (hf : ∀ i, AnalyticAt ℂ (f i) 0) :
    ∃ (d : ℕ) (l : Fin d → List (Vec n)) (B : Fin d → Vec p × Vec n → ℂ),
      (∀ j, AnalyticAt ℂ (B j) 0) ∧
        ∀ᶠ y in 𝓝 0, ∀ i, f i y = ∑ j, B j y * value (f i) (l j) y.1 := by
  obtain ⟨I,hI,b,c,hc,he⟩ := generated hf
  letI := hI
  let e := (Fintype.equivFin I).symm
  refine ⟨_, b ∘ e,c ∘ e,fun j => hc _,eventually_all.mpr fun i => ?_⟩
  filter_upwards [he i] with y hy
  rw [hy, ← Equiv.sum_comp e]
  rfl

end
end ZilberPink.Coordinates.Weierstrass.FiberJets
