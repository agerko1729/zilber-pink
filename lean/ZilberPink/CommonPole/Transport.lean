import ZilberPink.ARRegularHom
import ZilberPink.BBTModularTransport
import ZilberPink.BBTQuasiBranch
import ZilberPink.EllipticFactorTuple
import ZilberPink.HeckeLiftDetect
import ZilberPink.PartialTransport
import ZilberPink.PlaneVariationAtlas
import ZilberPink.RealizedFamilyHorizontal

/-!
# Integral period charts above the unbranched modular line

The derivative of the modular invariant has weight two. Its local
square roots select compatible signs for the modular transformations
between inverse branches.
-/

namespace ZilberPink.IncidenceCount.PeriodCharts

open Legendre CM Coordinates AffineLine Function Set Filter
open scoped Topology MatrixGroups
noncomputable section

variable {t z w : ℂ}

private theorem deriv_change (A : SL(2,ℤ)) (hz : 0 < z.im) :
    deriv Delta.J (frac A z) = (row A z 1)^2 * deriv Delta.J z := by
  have hd : 0 < (A : MatZ).det := by rw [A.property];norm_num
  have hr := row_ne hd hz
  have h (i) : HasDerivAt (fun t => row A t i) (A i 0:ℂ) z := by
    simpa [row] using ((hasDerivAt_id z).const_mul (A i 0:ℂ)).add_const (A i 1:ℂ)
  have he : (A 0 0:ℂ) * (A 1 1:ℂ) - A 0 1 * (A 1 0:ℂ) = 1 := by
    exact_mod_cast (Matrix.det_fin_two (A:MatZ)).symm.trans A.property
  have ha : HasDerivAt (frac A) (1/(row A z 1)^2) z :=
    ((h 0).div (h 1) hr).congr_deriv (by unfold row;congr 1;linear_combination he)
  have hf := (Delta.modular_J.analytic _ (frac_pos hd hz)).differentiableAt.hasDerivAt.comp z ha
  have hg : Delta.J =ᶠ[𝓝 z] Delta.J ∘ frac A := by
    filter_upwards [Complex.continuous_im.continuousAt.eventually (lt_mem_nhds hz)] with v hv
    exact (Delta.modular_J.frac A hv).symm
  rw [(hf.congr_of_eventuallyEq hg).deriv]
  field_simp

structure Sheet (f : ℂ → ℂ) where
  U : Set ℂ
  isOpen : IsOpen U
  v : ℂ → ℂ
  a : ℂ → ℂ
  pos : ∀ t ∈ U, 0 < (v t).im
  j : ∀ t ∈ U, Delta.J (v t) + 768 = f t
  root : ∀ t ∈ U, a t ^2 = deriv Delta.J (v t)
  nz : ∀ t ∈ U, a t ≠ 0
  analytic : ∀ t ∈ U, AnalyticAt ℂ v t
  cont : ∀ t ∈ U, ContinuousAt a t

theorem sheet_at {f : ℂ → ℂ} (hf : AnalyticAt ℂ f t) (hz : 0 < z.im)
    (hv : Delta.J z + 768 = f t) (h₀ : f t ≠ 0) (h₁ : f t ≠ 1728) :
    ∃ B : Sheet f, t ∈ B.U ∧ B.v t = z := by
  have h := Delta.modular_J.analytic z hz
  have hd := Legendre.Modular.deriv_J_ne hz (hv.trans_ne h₀) (hv.trans_ne h₁)
  obtain ⟨g,hg,he,hr⟩ : ∃ g : ℂ → ℂ, AnalyticAt ℂ g (Delta.J z) ∧ g (Delta.J z) = z ∧
      ∀ᶠ u in 𝓝 (Delta.J z), Delta.J (g u) = u :=
    ⟨_,h.analyticAt_localInverse hd,h.hasStrictDerivAt.eventually_left_inverse hd |>.self_of_nhds,
      h.hasStrictDerivAt.eventually_right_inverse hd⟩
  let b := fun t => f t - 768
  have hb : AnalyticAt ℂ b t := hf.sub analyticAt_const
  have eb : b t = Delta.J z := by unfold b;rw [←hv,add_sub_cancel_right]
  let v := g ∘ b
  have ev : v t = z := by simp only [v,comp_apply,eb,he]
  have ha : AnalyticAt ℂ v t := (eb.symm ▸ hg).comp hb
  let D := deriv Delta.J ∘ v
  have hn : D t ≠ 0 := by rwa [show D t = deriv Delta.J z by simp [D,ev]]
  have hD : AnalyticAt ℂ D t := (ev.symm ▸ h.deriv).comp ha
  let k := fun u => D u / D t
  let a := fun u => Complex.sqrt (k u) * Complex.sqrt (D t)
  have hk : k t ∈ Complex.slitPlane := by simp [k,hn]
  have hc : AnalyticAt ℂ a t :=
    ((Complex.differentiableOn_sqrt.analyticAt (Complex.isOpen_slitPlane.mem_nhds hk)).comp
      (hD.div analyticAt_const hn)).mul analyticAt_const
  have ea (u) : a u^2 = D u := by
    simp only [a,mul_pow,Legendre.sqrt_sq,k,div_mul_cancel₀ _ hn]
  have hne : a t ≠ 0 := fun e => hn (by rw [←ea,e,zero_pow (by decide)])
  have hj : ∀ᶠ u in 𝓝 t, Delta.J (v u)+768 = f u :=
    (hb.continuousAt.eventually (eb.symm ▸ hr)).mono fun u h => eq_sub_iff_add_eq.mp h
  have hp := (Complex.continuous_im.continuousAt.comp ha.continuousAt).eventually
    (lt_mem_nhds (show 0 < (v t).im by rwa [ev]))
  obtain ⟨U,hU,ho,ht⟩ := mem_nhds_iff.mp (hp.and (hj.and
    ((hc.continuousAt.eventually_ne hne).and (ha.eventually_analyticAt.and hc.eventually_analyticAt))))
  exact ⟨⟨U,ho,v,a,fun u hu => (hU hu).1,fun u hu => (hU hu).2.1,fun u _ => ea u,
    fun u hu => (hU hu).2.2.1,fun u hu => (hU hu).2.2.2.1,fun u hu => (hU hu).2.2.2.2.continuousAt⟩,ht,ev⟩

namespace Sheet
variable {f : ℂ → ℂ} (B C D : Sheet f)

private def Good (t : ℂ) (A : MatZ) : Prop :=
  A.det = 1 ∧ frac A (C.v t) = B.v t ∧ row A (C.v t) 1 * C.a t = B.a t

private theorem good (hb : t ∈ B.U) (hc : t ∈ C.U) : ∃ A, Good B C t A := by
  obtain ⟨A,hA⟩ := (Delta.J_eq_iff (B.pos t hb) (C.pos t hc)).mp
    (add_right_cancel ((B.j t hb).trans (C.j t hc).symm))
  have he : (row A (C.v t) 1 * C.a t)^2 = B.a t^2 := by
    rw [mul_pow,C.root t hc,B.root t hb,←deriv_change A (C.pos t hc),hA]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with he|he
  · exact ⟨A,A.property,hA,he⟩
  have hn (i) : row (-(A:MatZ)) (C.v t) i = -row A (C.v t) i := by
    simp [row,neg_add_rev,add_comm]
  refine ⟨-(A:MatZ),by simp [Matrix.det_neg],?_,by rw [hn,neg_mul,he,neg_neg]⟩
  simpa only [frac,hn,neg_div_neg_eq] using hA

private theorem unique (hc : t ∈ C.U) {A E : MatZ} (hA : Good B C t A) (hE : Good B C t E) : A = E := by
  have hz := C.pos t hc
  have hr : row A (C.v t) 1 = row E (C.v t) 1 :=
    mul_right_cancel₀ (C.nz t hc) (hA.2.2.trans hE.2.2.symm)
  have h (i : Fin 2) : row A (C.v t) i = row E (C.v t) i := by
    fin_cases i
    · have he := hA.2.1.trans hE.2.1.symm
      rw [frac,frac,←hr] at he
      exact (div_left_inj' (row_ne (by rw [hA.1];norm_num) hz)).mp he
    exact hr
  ext i j
  have hm := congrArg Complex.im (h i)
  have he : (A i 0:ℝ) = (E i 0:ℝ) := by
    apply mul_right_cancel₀ hz.ne'
    simpa [row,Complex.mul_im] using hm
  have hi : A i 0 = E i 0 := by exact_mod_cast he
  fin_cases j
  · exact hi
  simpa [row,hi] using h i

private def transition (t : ℂ) := Classical.epsilon (Good B C t)
private theorem spec (hb : t ∈ B.U) (hc : t ∈ C.U) : Good B C t (transition B C t) :=
  Classical.epsilon_spec (good B C hb hc)

private theorem same (hb : t ∈ B.U) : transition B B t = 1 :=
  unique B B hb (spec B B hb hb) ⟨Matrix.det_one,by simp [frac,row],by simp [row]⟩

private theorem compose (hb : t ∈ B.U) (hc : t ∈ C.U) (hd : t ∈ D.U) :
    transition B C t * transition C D t = transition B D t := by
  obtain ⟨he,hf,hg⟩ := spec B C hb hc
  obtain ⟨he',hf',hg'⟩ := spec C D hc hd
  have hpos : 0 < (transition C D t).det := by rw [he'];norm_num
  refine unique B D hd ⟨by rw [Matrix.det_mul,he,he',mul_one],?_,?_⟩ (spec B D hb hd)
  · rw [frac_mul _ hpos (D.pos t hd),hf',hf]
  rw [row_mul _ hpos (D.pos t hd),hf',mul_assoc,hg',hg]

private theorem local_transition (hb : t ∈ B.U) (hc : t ∈ C.U) :
    ∀ᶠ u in 𝓝 t, transition B C u = transition B C t := by
  obtain ⟨hd,he,hr⟩ := spec B C hb hc
  let A : SL(2,ℤ) := ⟨transition B C t,hd⟩
  let v := frac A ∘ C.v
  have ha : ContinuousAt v t :=
    (analytic_frac (by rw [A.property];norm_num) (C.pos t hc)).continuousAt.comp (C.analytic t hc).continuousAt
  have ht : deriv Delta.J (B.v t) ≠ 0 := by rw [←B.root t hb];exact pow_ne_zero _ (B.nz t hb)
  obtain ⟨g,hg⟩ : ∃ g : ℂ → ℂ, ∀ᶠ u in 𝓝 (B.v t), g (Delta.J u) = u :=
    ⟨_,(Delta.modular_J.analytic _ (B.pos t hb)).hasStrictDerivAt.eventually_left_inverse ht⟩
  let a := fun u => row A (C.v u) 1 * C.a u
  have hata : ContinuousAt a t :=
    ((continuousAt_const.mul (C.analytic t hc).continuousAt).add continuousAt_const).mul (C.cont t hc)
  have hn : a t+B.a t ≠ 0 := by rw [show a t = B.a t from hr,←two_mul];exact mul_ne_zero two_ne_zero (B.nz t hb)
  filter_upwards [B.isOpen.eventually_mem hb,C.isOpen.eventually_mem hc,(B.analytic t hb).continuousAt.eventually hg,
    ha.eventually (show ∀ᶠ u in 𝓝 (v t), g (Delta.J u) = u by rwa [show v t = B.v t from he]),
    (hata.add (B.cont t hb)).eventually_ne hn] with u hu hu' h₁ h₂ hn
  have e : frac A (C.v u) = B.v u := h₂.symm.trans ((congrArg g ((Delta.modular_J.frac A (C.pos u hu')).trans
    (add_right_cancel ((C.j u hu').trans (B.j u hu).symm)))).trans h₁)
  have ea : a u^2 = B.a u^2 := by
    unfold a; rw [mul_pow,C.root u hu',B.root u hu,←deriv_change A (C.pos u hu'),e]
  exact unique B C hu' (spec B C hu hu') ⟨hd,e,
    (sq_eq_sq_iff_eq_or_eq_neg.mp ea).resolve_right fun h => hn (add_eq_zero_iff_eq_neg.mpr h)⟩
end Sheet

variable {E : Finset ℂ}

theorem near_of_coord {x : Space E} {P : ℂ → Prop} (h : ∀ᶠ t in 𝓝 (coord x), P t) :
    (model E).Near x (fun y => P (coord y)) := by
  refine ⟨0,by simp,{v | P (v 1)},?_,fun y _ hy => ?_⟩
  · rw [chart_zero]
    exact (continuous_apply 1).continuousAt.eventually h
  simpa [chart_zero] using hy

def charts {f : ℂ → ℂ} (B : Space E → Sheet f) (h : ∀ x, coord x ∈ (B x).U) : UpperCharts (model E) where
  patch i := coord ⁻¹' (B i).U
  covers := h
  openPatch i _ hu := near_of_coord ((B i).isOpen.eventually_mem hu)
  change i j x := Sheet.transition (B i) (B j) (coord x)
  id_change i _ hi := Sheet.same (B i) hi
  cocycle i j k _ hi hj hk := Sheet.compose (B i) (B j) (B k) hi hj hk
  locallyConstant i j _ hi hj := near_of_coord (Sheet.local_transition (B i) (B j) hi hj)
  det i j _ hi hj := (Sheet.spec (B i) (B j) hi hj).1
  value i x := (B i).v (coord x)
  pos i _ hi := (B i).pos _ hi
  analytic i _ g hf hi := ((B i).analytic _ hi).comp (f:=coord ∘ g) (x:=0) (Fuchsian.RealizedFamily.analytic_coord hf)
  mobius i j x hi hj := by
    obtain ⟨hd,he,_⟩ := Sheet.spec (B i) (B j) hi hj
    exact (div_eq_iff (row_ne (by rw [hd];norm_num) ((B j).pos _ hj))).mp he

/-- Any prescribed marking at a point extends to an integral
variation on the punctured affine line. -/
theorem exists_charts {f : ℂ → ℂ} (hf : ∀ t, AnalyticAt ℂ f t)
    (he : ∀ t ∉ E, f t ≠ 0 ∧ f t ≠ 1728) {x : Space E} (hz : 0 < z.im)
    (hv : Delta.J z+768 = f (coord x)) :
    ∃ A : UpperCharts (model E), A.value x x = z ∧
      ∀ i y, y ∈ A.patch i → Delta.J (A.value i y)+768 = f (coord y) := by
  classical
  have h (y : Space E) : ∃ B : Sheet f, coord y ∈ B.U ∧ (y = x → B.v (coord y) = z) := by
    obtain ⟨h₀,h₁⟩ := he _ (coord_notMem y)
    by_cases ey : y = x
    · subst y
      obtain ⟨B,hB,hz⟩ := sheet_at (hf _) hz hv h₀ h₁
      exact ⟨B,hB,fun _ => hz⟩
    obtain ⟨w,hw,ew⟩ := HeckeLift.exists_value (f (coord y))
    obtain ⟨B,hB,_⟩ := sheet_at (hf _) hw ew h₀ h₁
    exact ⟨B,hB,fun e => (ey e).elim⟩
  choose B hB hz using h
  exact ⟨charts B hB,hz _ rfl,fun i y h => (B i).j (coord y) h⟩

end
end ZilberPink.IncidenceCount.PeriodCharts

/-! Continuation of a polynomial germ in elliptic periods around every loop. -/

namespace ZilberPink.IncidenceCount.PeriodCharts

open Legendre Coordinates AffineLine PlaneVariation Function Set Filter
open scoped Topology MatrixGroups
noncomputable section

variable {E : Finset ℂ} {x y : Space E} {n : ℕ} {z : ℂ}

def lin (T : Mat 2) (z : ℂ) (i : Fin 2) := T i 0*z + T i 1

def act (T : Mat 2) (z : ℂ) := lin T z 0 / lin T z 1

@[simp] theorem act_one (z : ℂ) : act 1 z = z := by simp [act,lin]

theorem lin_mul (A : Mat 2) {B : Mat 2} (h : lin B z 1 ≠ 0) (i : Fin 2) :
    lin (A*B) z i = lin A (act B z) i * lin B z 1 := by
  change _ = (_ * (lin B z 0 / lin B z 1) + _) * _
  rw [add_mul,mul_assoc,div_mul_cancel₀ _ h]
  simp only [lin,Matrix.mul_apply,Fin.sum_univ_two]
  ring

theorem act_mul (A : Mat 2) {B : Mat 2} (h : lin B z 1 ≠ 0) :
    act (A*B) z = act A (act B z) := by
  rw [act,lin_mul A h,lin_mul A h,mul_div_mul_right _ _ h]
  rfl

theorem nonzero_lin {e : RationalChange 2} (he : e ∈ Legendre.Modular.level) (hz : 0 < z.im) :
    lin e.l z 1 ≠ 0 := by
  obtain ⟨g,rfl⟩ := (Legendre.Modular.mem_level_iff _).mp he
  exact CM.row_ne (A:=(g:CM.MatZ)) (by rw [g.property];norm_num) hz

variable (A : UpperCharts (model E))

theorem analytic_value (i : Space E) (h : x ∈ A.patch i) :
    AnalyticAt ℂ (A.value i ∘ line E) (coord x) := by
  have hf := (line_curve E _ (coord_notMem x)).plot
  have ha := A.analytic i _ _ hf (by simpa using h)
  let c := fun t : ℂ => fun _ : Fin 1 => t - coord x
  have hc : AnalyticAt ℂ c (coord x) := analyticAt_pi_iff.mpr fun _ => analyticAt_id.sub analyticAt_const
  simpa [Function.comp_def,c] using ha.comp_of_eq hc (show c (coord x) = 0 from funext fun _ => sub_self _)

private theorem along_level (γ : Path ((model E).point x) ((model E).point y)) (t : unitInterval) :
    A.variation.transportAlong γ t ∈ Legendre.Modular.level := by
  let V := A.variation
  let G := Legendre.Modular.level
  have ht : IsLocallyConstant (fun t => V.transportAlong γ t ∈ G) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro u
    filter_upwards [V.transportAlong_near γ u] with v hv
    obtain ⟨h,he⟩ := hv
    have hl : V.transition h (V.covers _) ∈ G := ⟨V.transition_integral h (V.covers _),A.isometry h (V.covers _)⟩
    rw [←he]
    exact propext (G.mul_mem_cancel_left hl).symm
  have he := ht.apply_eq_of_preconnectedSpace t 1
  change V.transportAlong γ t ∈ G
  rw [he,V.transportAlong_one]
  exact ⟨V.transportChange_integral γ,V.transportChange_isometry γ⟩

private theorem near_germ {g : ℂ → ℂ} (h : AnalyticAt ℂ g z) :
    ∀ᶠ y in 𝓝 z, ((∀ᶠ t in 𝓝 y, g t = 0) ↔ (∀ᶠ t in 𝓝 z, g t = 0)) := by
  by_cases he : ∀ᶠ t in 𝓝 z, g t = 0
  · exact he.eventually_nhds.mono fun _ hy => iff_of_true hy he
  have hh := h.eventually_eq_zero_or_eventually_ne_zero.resolve_left he
  filter_upwards [eventually_nhdsWithin_iff.mp hh] with y hy
  refine iff_of_false ?_ he
  intro hf
  by_cases ey : y = z
  · exact he (ey ▸ hf)
  exact hy ey hf.self_of_nhds

private def liftValue (γ : Path ((model E).point x) ((model E).point y))
    (t : unitInterval) (w : ℂ) :=
  act ((A.variation.transportAlong γ t)⁻¹).l (A.value ((model E).value (γ t)) (line E w))

private theorem near_lift (γ : Path ((model E).point x) ((model E).point y)) (t : unitInterval) :
    ∀ᶠ s in 𝓝 t, liftValue A γ s =ᶠ[𝓝 (coord ((model E).value (γ s)))] liftValue A γ t := by
  let B := A.variation
  let b := fun s => (model E).value (γ s)
  filter_upwards [B.transportAlong_near γ t] with s hs
  obtain ⟨h,he⟩ := hs
  have h' := A.covers (b s)
  let T := B.transition h h'
  have ht : (B.transportAlong γ s)⁻¹ = (B.transportAlong γ t)⁻¹*T := by
    rw [←he,show T.comp _ = T * B.transportAlong γ s from rfl,mul_inv_rev,mul_assoc,inv_mul_cancel,mul_one]
  have he' : (model E).Near (b s) (fun u => u ∈ A.patch (b t) ∧ u ∈ A.patch (b s) ∧
      A.change (b t) (b s) u = A.change (b t) (b s) (b s)) :=
    (A.openPatch _ _ h).and ((A.openPatch _ _ h').and (A.locallyConstant _ _ _ h h'))
  filter_upwards [(line_curve E).near (coord_notMem (b s)) (by rwa [line_coord])] with u hu
  obtain ⟨hu,hv,hw⟩ := hu
  have hn : lin T.l (A.value (b s) (line E u)) 1 ≠ 0 :=
    CM.row_ne (A:=A.change (b t) (b s) (b s)) (by rw [A.det _ _ _ h h'];norm_num) (A.pos _ _ hv)
  have eh : act T.l (A.value (b s) (line E u)) = A.value (b t) (line E u) := by
    apply (div_eq_iff hn).mpr
    have hg := A.mobius _ _ _ hu hv
    rw [hw] at hg
    exact hg
  unfold liftValue
  rw [ht,RationalChange.mul_l,act_mul _ hn,eh]

private theorem lift_analytic (γ : Path ((model E).point x) ((model E).point y)) (t : unitInterval) :
    AnalyticAt ℂ (liftValue A γ t) (coord ((model E).value (γ t))) := by
  let b := (model E).value (γ t)
  let T := (A.variation.transportAlong γ t)⁻¹
  have h := analytic_value A b (A.covers b)
  have he (i) : AnalyticAt ℂ (fun w => lin T.l (A.value b (line E w)) i) (coord b) :=
    (analyticAt_const.mul h).add analyticAt_const
  apply (he 0).div (he 1)
  rw [line_coord]
  exact nonzero_lin (Legendre.Modular.level.inv_mem (along_level A γ t)) (A.pos _ _ (A.covers b))

variable (U : Fin n → UpperCharts (model E)) (p : MvPolynomial (Fin n) ℂ)

theorem germ_loop (γ : Path ((model E).point x) ((model E).point x))
    (he : ∀ᶠ w in 𝓝 (coord x), MvPolynomial.eval (fun i => (U i).value x (line E w)) p = 0) :
    MvPolynomial.eval (fun i => act ((U i).variation.transportChange γ).l ((U i).value x x)) p = 0 := by
  let b := fun s => (model E).value (γ.symm s)
  let f := fun s w => MvPolynomial.eval (fun i => liftValue (U i) γ.symm s w) p
  let H := fun s => ∀ᶠ w in 𝓝 (coord (b s)), f s w = 0
  have hl : IsLocallyConstant H := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro s
    have ha : AnalyticAt ℂ (f s) (coord (b s)) :=
      AnalyticAt.aeval_mvPolynomial (fun i => lift_analytic (U i) γ.symm s) p
    have hnear := near_of_coord (x:=b s) (near_germ ha)
    have hh := ((model E).eventually_point_iff (b s) (fun y =>
      (∀ᶠ w in 𝓝 (coord ((model E).value y)), f s w = 0) ↔ H s)).mpr hnear
    filter_upwards [γ.symm.continuous.continuousAt.eventually hh,
      eventually_all.mpr (fun i => near_lift (U i) γ.symm s)] with t ht hv
    have hf : f t =ᶠ[𝓝 (coord (b t))] f s := by
      filter_upwards [eventually_all.mpr hv] with w hw
      exact congrArg (fun v => MvPolynomial.eval v p) (funext hw)
    exact propext ((eventually_congr (hf.mono fun _ h => by rw [h])).trans ht)
  have h₀ : RationalChange.ofLattice (LinearEquiv.refl ℤ (Fin 2 → ℤ)) = 1 := by
    apply RationalChange.eq_of_left_eq
    simp [RationalChange.ofLattice,LinearMap.toMatrix'_id]
  have e₀ : H 0 := by
    simpa only [H,f,liftValue,b,Path.source,ProjectiveModel.value_point,Variation.transportAlong_zero,
      h₀,inv_one,RationalChange.one_l,act_one] using he
  have e₁ : H 1 := (hl.apply_eq_of_preconnectedSpace 0 1) ▸ e₀
  simpa only [f,liftValue,b,Path.target,ProjectiveModel.value_point,Variation.transportAlong_one,
    Variation.transportChange_symm,inv_inv,line_coord] using e₁.self_of_nhds

open Legendre.Factors

private theorem first_projection {r : ℕ} (T : Mat 2) (S : Mat r) :
    ((1:Mat 2) * (HodgeSum.projLeft 2 r).q) * HodgeSum.block T S = T * ((1:Mat 2) * (HodgeSum.projLeft 2 r).q) := by
  rw [Matrix.one_mul,HodgeSum.project_left]

private theorem last_projection {r : ℕ} (T : Mat 2) (S : Mat r) {A : Mat 2}
    (D : MTQuotient r 2) (h : D.q * S = A * D.q) :
    (D.q * (HodgeSum.projRight 2 r).q) * HodgeSum.block T S = A * (D.q * (HodgeSum.projRight 2 r).q) := by
  rw [Matrix.mul_assoc,HodgeSum.project_right,←Matrix.mul_assoc,h,Matrix.mul_assoc]

/-- Use projections of the Hodge decomposition that also commute
with integral transport in the chosen markings. -/
theorem projects (x : Space E) :
    ∃ D : Decomposition (system U).V.label ((system U).V.H x x) (fun i => (U i).value x x),
      ∀ i (γ : Path ((model E).point x) ((model E).point x)),
        (D.q i).q * ((system U).V.transportChange γ).l = ((U i).variation.transportChange γ).l * (D.q i).q := by
  induction n with
  | zero => exact ⟨decomposition U x,fun i => i.elim0⟩
  | succ k ih =>
    let A := elliptic (U 0)
    let B := system (Fin.tail U)
    obtain ⟨D,hD⟩ := ih (Fin.tail U)
    let C := Decomposition.single (I:=Unit) ((U 0).pos _ _ ((U 0).covers x))
    have e : system U = A.plus B := by unfold system joint;rw [List.ofFn_succ];rfl
    rw [e]
    let f : Fin (k+1) → Unit ⊕ Fin k := Fin.cases (.inl ()) .inr
    have hf : Surjective f := by
      rintro (⟨⟩ | i)
      · exact ⟨0,rfl⟩
      exact ⟨i.succ,rfl⟩
    refine ⟨(C.plus D).reindex f hf (by intro i;induction i using Fin.cases <;> rfl),?_⟩
    intro i γ
    have he : ((A.plus B).V.transportChange γ).l = HodgeSum.block (A.V.transportChange γ).l (B.V.transportChange γ).l :=
      A.V.directSum_transport B.V (A.weight.trans B.weight.symm) γ
    rw [he]
    induction i using Fin.cases with
    | zero => exact first_projection (A.V.transportChange γ).l (B.V.transportChange γ).l
    | succ i => exact last_projection (A.V.transportChange γ).l (B.V.transportChange γ).l (D.q i) (hD i γ)

private theorem regular_ratio {r : ℕ} {a b : Fin n → Mat r → ℂ}
    (ha : ∀ i, FrameRegular (a i)) (hb : ∀ i, FrameRegular (b i)) :
    ∃ u v : Mat r → ℂ, FrameRegular u ∧ FrameRegular v ∧
      ∀ T, (∀ i, b i T ≠ 0) → v T ≠ 0 ∧ MvPolynomial.eval (fun i => a i T/b i T) p = u T/v T := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨_,_,FrameRegular.const c,FrameRegular.const 1,fun _ _ => by simp⟩
  | add p q hp hq =>
    obtain ⟨u,v,hu,hv,h⟩ := hp
    obtain ⟨s,t,hs,ht,g⟩ := hq
    refine ⟨_,_,(hu.mul ht).add (hv.mul hs),hv.mul ht,fun T hT => ?_⟩
    obtain ⟨h₁,e₁⟩ := h T hT
    obtain ⟨h₂,e₂⟩ := g T hT
    exact ⟨mul_ne_zero h₁ h₂,by rw [map_add,e₁,e₂];field_simp⟩
  | mul_X p i hp =>
    obtain ⟨u,v,hu,hv,h⟩ := hp
    refine ⟨_,_,hu.mul (ha i),hv.mul (hb i),fun T hT => ?_⟩
    obtain ⟨h₁,e₁⟩ := h T hT
    exact ⟨mul_ne_zero h₁ (hT i),by rw [map_mul,MvPolynomial.eval_X,e₁,div_mul_div_comm]⟩

theorem germ_orbit (D : Decomposition (system U).V.label ((system U).V.H x x) (fun i => (U i).value x x))
    (hD : ∀ i (γ : Path ((model E).point x) ((model E).point x)),
        (D.q i).q * ((system U).V.transportChange γ).l = ((U i).variation.transportChange γ).l * (D.q i).q)
    (he : ∀ᶠ w in 𝓝 (coord x), MvPolynomial.eval (fun i => (U i).value x (line E w)) p = 0)
    {T : Mat (system U).r} (ht : T ∈ (system U).V.algebraicMonodromy x)
    (hn : ∀ i, lin ((D.q i).l T) ((U i).value x x) 1 ≠ 0) :
    MvPolynomial.eval (fun i => act ((D.q i).l T) ((U i).value x x)) p = 0 := by
  have h (k) (i) : FrameRegular (fun B => lin ((D.q i).l B) ((U i).value x x) k) := by
    have h' (j) : FrameRegular (fun B => (D.q i).l B k j) :=
      FrameRegular.sum Finset.univ fun b => (FrameRegular.sum Finset.univ fun a =>
        (FrameRegular.const ((D.q i).q k a)).mul (FrameRegular.entry a b)).mul (FrameRegular.const ((D.q i).sectionMap b j))
    exact ((h' 0).mul (FrameRegular.const _)).add (h' 1)
  obtain ⟨u,v,hu,_,hg⟩ := regular_ratio p (h 0) (h 1)
  have hz : u T = 0 := by
    refine hu.zero_of_mem_closure ?_ ?_ ht
    · rintro _ ⟨e,_,rfl⟩
      exact e.det_left_ne_zero
    rintro _ ⟨e,⟨γ,rfl⟩,rfl⟩
    have hq (i) := (D.q i).l_eq (hD i γ)
    have hs := hg ((system U).V.transportChange γ).l
      (fun i => by rw [hq];exact nonzero_lin ((U i).monodromy_le_level x ⟨γ,rfl⟩) (D.pos i))
    have hh := germ_loop U p γ he
    simp only [hq] at hs
    exact (div_eq_zero_iff.mp (hs.2.symm.trans hh)).resolve_right hs.1
  exact (hg T hn).2.trans (by rw [hz,zero_div])

end
end ZilberPink.IncidenceCount.PeriodCharts
