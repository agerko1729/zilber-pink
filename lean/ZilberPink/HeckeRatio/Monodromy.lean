import ZilberPink.NodeHeckeForms
import ZilberPink.CorrespondenceRankRational
import ZilberPink.LocalBranchEquations

/-!
# Continuing an identity between modular discriminants

The second row of a matrix fixes the linear factor multiplying
the discriminant. It transforms by inverse transport when the
local marking changes. The scalar coefficient is single-valued
and holomorphic on the smooth model.
-/

namespace ZilberPink.Legendre.CM.Node.Continuation
open Coordinates Set Filter unitInterval
open scoped Topology
noncomputable section
variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {x y i : X} {A B : UpperCharts M} {T U : Mat 2} {f : X → ℂ}

def line (T : Mat 2) (z : ℂ) : ℂ := T 1 0*z + T 1 1

def form (T : Mat 2) (z : ℂ) : ℂ := line T z ^ 12 * disc z

theorem form_analytic (T : Mat 2) {z : ℂ} (h : 0 < z.im) : AnalyticAt ℂ (form T) z :=
  ((((analyticAt_const.mul analyticAt_id).add analyticAt_const).pow 12).mul
    (lift_analytic CuspForm.discriminant h))

def Holds (A B : UpperCharts M) (T U : Mat 2) (f : X → ℂ) (i x : X) :=
  M.Near x (fun y => form T (A.value i y) = f y * form U (B.value i y))

private theorem change_form (T : Mat 2) (A : UpperCharts M) (hi : x ∈ A.variation.patch i) :
    M.Near x (fun y => form T (A.value i y) =
      form (T * (A.variation.transition hi (A.variation.covers x)).l) (A.value x y)) := by
  let g : Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨A.change i x x,A.det i x x hi (A.covers x)⟩
  have hg : 0 < (g:MatZ).det := by rw [g.property];norm_num
  apply ((A.openPatch i x hi).and ((A.openPatch x x (A.covers x)).and
    (A.locallyConstant i x x hi (A.covers x)))).mono
  rintro y ⟨hi',hx,he⟩
  let z := A.value x y
  have hz : 0 < z.im := A.pos x y hx
  have ha := A.mobius i x y hi' hx
  rw [he] at ha
  have hv : A.value i y = frac g z := (eq_div_iff (row_ne hg hz)).mpr ha.symm
  have hr : line (T * (A.variation.transition hi (A.variation.covers x)).l) z =
      line T (A.value i y) * row g z 1 := by
    change line (T*(g:MatZ).map (Int.castRingHom ℂ)) z = _
    change row g z 0 = A.value i y * row g z 1 at ha
    simp only [line,row,Matrix.mul_apply,Fin.sum_univ_two,Matrix.map_apply] at ha ⊢
    linear_combination T 1 0 * ha
  change form T _ = form _ z
  simp only [form,hr,hv,disc_action g hz,mul_pow,mul_assoc]

private theorem near_holds {d : ℕ} (L : M.LocalPlot univ x d) (hf : M.GermAnalytic f x) :
    M.Near x (fun y => Holds A B T U f x y ↔ Holds A B T U f x x) := by
  have h (C : UpperCharts M) (R : Mat 2) : AnalyticAt ℂ (fun s => form R (C.value x (L.g s))) 0 := by
    have hh := C.analytic x d L.g L.plot (by rw [L.center];exact C.covers x)
    exact (form_analytic R (C.pos x x (C.covers x))).comp_of_eq hh (by simp [L.center])
  let a := fun y (_ : Fin 1) => form T (A.value x y)
  let b := fun y (_ : Fin 1) => f y * form U (B.value x y)
  have ha : M.GermAnalytic a x := ProjectiveModel.GermAnalytic.of_plot L
    (AnalyticAt.pi fun _ => h A T)
  have hb : M.GermAnalytic b x := ProjectiveModel.GermAnalytic.of_plot L
    (AnalyticAt.pi fun _ => ((L.center.symm ▸ hf).plot L.plot).mul (h B U))
  have he (y : X) : a y = b y ↔ form T (A.value x y) = f y * form U (B.value x y) :=
    ⟨fun h => congrFun h 0,fun h => funext fun _ => h⟩
  simpa only [he,Holds] using L.near_germ_eq_iff ha hb

theorem changed {T' U' : Mat 2} (hi : x ∈ A.variation.patch i) (hj : x ∈ B.variation.patch i)
    (ha : T' = T*(A.variation.transition hi (A.variation.covers x)).l)
    (hb : U' = U*(B.variation.transition hj (B.variation.covers x)).l) :
    Holds A B T' U' f x x ↔ Holds A B T U f i x := by
  rw [ha,hb]
  have h := (change_form T A hi).and (change_form U B hj)
  constructor
  · intro he
    exact (h.and he).mono fun _ h => by rw [h.1.1,h.1.2,h.2]
  intro he
  exact (h.and he).mono fun _ h => by rw [←h.1.1,←h.1.2,h.2]

theorem Holds.along [IrreducibleSpace X] (h : Holds A B T U f x x)
    (hs : M.Smooth) (hf : ∀ x, M.GermAnalytic f x) (γ : Path (M.point x) (M.point y)) :
    Holds A B (T * (A.variation.transportChange γ).v) (U * (B.variation.transportChange γ).v)
      f y y := by
  let a := fun t : I => M.value (γ t)
  let F := fun t => T * (A.variation.transportAlong γ t).v
  let G := fun t => U * (B.variation.transportAlong γ t).v
  let P := fun t => Holds A B (F t) (G t) f (a t) (a t)
  have hl : IsLocallyConstant P := by
    refine (IsLocallyConstant.iff_eventually_eq P).mpr fun t => ?_
    obtain ⟨L⟩ := hs.2.exists_local_plot (a t)
    have hh : ∀ᶠ z in 𝓝 (γ t), Holds A B (F t) (G t) f (a t) (M.value z) ↔ P t :=
      (M.eventually_point_iff (a t) _).mpr (near_holds L (hf (a t)))
    filter_upwards [A.variation.transportAlong_near γ t,B.variation.transportAlong_near γ t,
      (γ.continuous.tendsto t).eventually hh] with u hu hv he
    obtain ⟨hu,hu'⟩ := hu
    obtain ⟨hv,hv'⟩ := hv
    refine propext ((changed (T:=F t) (U:=G t) (T':=F u) (U':=G u) hu hv ?_ ?_).trans he)
    · unfold F
      rw [←hu']
      simp only [RationalChange.comp,mul_assoc,RationalChange.vl,mul_one]
    unfold G
    rw [←hv']
    simp only [RationalChange.comp,mul_assoc,RationalChange.vl,mul_one]
  have h₀ (C : UpperCharts M) : (C.variation.transportAlong γ 0).v = 1 := by
    simp [RationalChange.ofLattice,LinearMap.toMatrix'_id]
  have h₁ (C : UpperCharts M) : (C.variation.transportAlong γ 1).v =
      (C.variation.transportChange γ).v := by simp
  have he := hl.apply_eq_of_preconnectedSpace 0 1
  simp only [P,a,F,G,mul_one,Path.source,Path.target,ProjectiveModel.value_point,h₀,h₁] at he
  exact he.mp h

end
end ZilberPink.Legendre.CM.Node.Continuation

/-!
# Rigidity of the discriminant ratio on a smooth model

A nonconstant elliptic period has irreducible monodromy.
A loop therefore moves any rational row to an independent
one. Comparing two discriminant identities then recovers a
projective relation from a locally constant twelfth root.
-/

namespace ZilberPink.Legendre.CM.Node.Continuation
open Coordinates Set Filter
open scoped Topology
noncomputable section

private theorem line_ne (T : RationalChange 2) {z : ℂ} (hz : 0 < z.im) : line T.l z ≠ 0 := by
  intro he
  obtain ⟨a,ha⟩ := T.l_rat 1 0
  obtain ⟨b,hb⟩ := T.l_rat 1 1
  have hu : (a:ℂ)*z+b=0 := by simpa [line,ha,hb] using he
  have hv : (a:ℝ)*z.im=0 := by simpa [Complex.mul_im] using congrArg Complex.im hu
  have hn : a = 0 := by exact_mod_cast (mul_eq_zero.mp hv).resolve_right hz.ne'
  have hm : b = 0 := by simpa [hn] using hu
  have hk := congrArg (fun M : Mat 2 => M 1 1) T.lv
  simp [Matrix.mul_apply,Fin.sum_univ_two,←ha,←hb,hn,hm] at hk

private def wedge (T U : Mat 2) := T 1 0*U 1 1-T 1 1*U 1 0

private theorem moved {G : Type} [Group G] {ρ : G →* Mat 2}
    (h : Scott.Irreducible ρ) (T : RationalChange 2) :
    ∃ g, wedge T.l (T.l * ρ g) ≠ 0 := by
  by_contra! hh
  let K := ((LinearMap.proj (R:=ℂ) (φ:=fun _ : Fin 2 => ℂ) 1).comp T.l.mulVecLin).ker
  have hv (v : Vec 2) : v ∈ K ↔ T.l 1 0*v 0+T.l 1 1*v 1 = 0 := by
    change T.l.mulVec v 1 = 0 ↔ _
    rw [Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  have ha : T.l 1 0 ≠ 0 ∨ T.l 1 1 ≠ 0 := by
    by_contra! hn
    exact line_ne T (z:=Complex.I) (by simp) (by simp [line,hn.1,hn.2])
  have hk (g) (v : Vec 2) (he : v ∈ K) : (ρ g).mulVec v ∈ K := by
    change T.l.mulVec ((ρ g).mulVec v) 1 = 0
    rw [Matrix.mulVec_mulVec,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
    let S := T.l * ρ g
    change S 1 0*v 0+S 1 1*v 1 = 0
    have hi : T.l 1 0*S 1 1-T.l 1 1*S 1 0 = 0 := hh g
    rw [hv] at he
    rcases ha with h₁|h₂
    · apply mul_left_cancel₀ h₁
      linear_combination S 1 0*he+v 1*hi
    apply mul_left_cancel₀ h₂
    linear_combination S 1 1*he-v 0*hi
  rcases h K hk with he|he
  · have hw : ![T.l 1 1,-T.l 1 0] ∈ K := by rw [hv]; simp;ring
    rw [he,Submodule.mem_bot] at hw
    rcases ha with h₁|h₂
    · exact h₁ (by simpa using congrFun hw 1)
    exact h₂ (by simpa using congrFun hw 0)
  exact line_ne T (z:=Complex.I) (by simp)
    (by simpa [line] using (hv ![Complex.I,1]).mp (by rw [he];trivial))

private theorem root_constant {Y : Type} [TopologicalSpace Y] {a : Y} {g : Y → ℂ}
    (hg : ContinuousAt g a) (h : ∀ᶠ y in 𝓝 a, g y ^ 12 = 1) :
    ∀ᶠ y in 𝓝 a, g y = g a := by
  let p := (Polynomial.X : Polynomial ℂ)^12-1
  have hp : p ≠ 0 := by
    intro he
    have ht := congrArg (Polynomial.eval 0) he
    simp [p] at ht
  let S := {t | p.IsRoot t} \ {g a}
  have hs : IsClosed S := ((Polynomial.finite_setOf_isRoot hp).subset diff_subset).isClosed
  filter_upwards [hg.eventually (hs.isOpen_compl.mem_nhds (show g a ∈ Sᶜ by simp [S])),h] with y hy h'
  by_contra he
  exact hy ⟨by simp [Polynomial.IsRoot,p,h'],he⟩

private theorem wedge_eq (T S : Mat 2) (z w : ℂ) :
    line T z * line S w - line T w * line S z = wedge T S * (z-w) := by
  unfold line wedge
  ring

private theorem from_cross {Y : Type} [TopologicalSpace Y] {a : Y} {g k : Y → ℂ}
    {T S U R : Mat 2} {c : ℂ} (hc : c ≠ 0) (hm : wedge T S ≠ 0)
    (hn : ¬ ∀ᶠ y in 𝓝 a, g y = g a)
    (hR : ∀ᶠ y in 𝓝 a, line R (k y) ≠ 0) (hU : line U (k a) ≠ 0)
    (he : ∀ᶠ y in 𝓝 a, line T (g y)*line R (k y) = c*line S (g y)*line U (k y)) :
    ∃ W : Mat 2, W.det ≠ 0 ∧ ∀ᶠ y in 𝓝 a, Matches W (g y) (k y) := by
  have h' : wedge U R ≠ 0 := by
    intro hh
    apply hn
    filter_upwards [he,hR] with y hy hr
    have hw := wedge_eq U R (k y) (k a)
    rw [hh,zero_mul] at hw
    have h₀ := he.self_of_nhds
    have hu : line T (g y)*line S (g a) - line T (g a)*line S (g y) = 0 := by
      apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hc hr) hU)
      linear_combination -line T (g y)*line R (k y)*h₀ +
        line T (g a)*line R (k a)*hy + c*line T (g a)*line S (g y)*hw
    rw [wedge_eq] at hu
    exact sub_eq_zero.mp ((mul_eq_zero.mp hu).resolve_left hm)
  let W : Mat 2 := !![c*U 1 1*S 1 0-R 1 1*T 1 0,c*U 1 1*S 1 1-R 1 1*T 1 1;
    R 1 0*T 1 0-c*U 1 0*S 1 0,R 1 0*T 1 1-c*U 1 0*S 1 1]
  have hd : W.det = c*wedge U R*wedge T S := by
    simp [W,wedge,Matrix.det_fin_two]
    ring
  refine ⟨W,hd.symm ▸ mul_ne_zero (mul_ne_zero hc h') hm,?_⟩
  filter_upwards [he] with y hy
  unfold line at hy
  simp [Matches,W]
  linear_combination -hy

private theorem root_ratio {p q r s x y : ℂ} (hx : x ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (h : p^12*x = r^12*y) (h' : q^12*x = s^12*y) : (p*s/(q*r))^12 = 1 := by
  rw [div_pow,div_eq_one_iff_eq (pow_ne_zero _ (mul_ne_zero hq hr)),mul_pow,mul_pow]
  apply mul_right_cancel₀ hx
  linear_combination s^12*h-r^12*h'

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ}
    {M : ProjectiveModel X n} {x : X} {A B : UpperCharts M} {T U : RationalChange 2} {f : X → ℂ}

/-- A single-valued holomorphic ratio forces a rational period match. -/
theorem Holds.rational (h : Holds A B T.l U.l f x x)
    (hs : M.Smooth) (hf : ∀ y, M.GermAnalytic f y)
    (hn : ¬ M.Near x (fun y => A.value x y = A.value x x)) :
    ∃ W : RationalChange 2, MatchGerm A B W.l x x := by
  obtain ⟨L⟩ := hs.2.exists_local_plot x
  have hi := A.variation.irreducible_two_of_period hs x (period_pos_of_nonconstant A L hn)
  obtain ⟨g,hg⟩ := moved hi T
  obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
  change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = g at hγ
  subst g
  let S := T.comp (A.variation.transportChange γ)
  let R := U.comp (B.variation.transportChange γ)
  change wedge T.l S.l ≠ 0 at hg
  have hh := h.along hs hf γ.symm
  rw [A.variation.transportChange_symm,B.variation.transportChange_symm] at hh
  change Holds A B S.l R.l f x x at hh
  let a := A.value x ∘ M.value
  let b := B.value x ∘ M.value
  let p := M.point x
  let k := fun y => line T.l (a y)*line R.l (b y)/(line S.l (a y)*line U.l (b y))
  have ha : 0 < (a p).im := by simpa [a,p] using A.pos x x (A.covers x)
  have hb : 0 < (b p).im := by simpa [b,p] using B.pos x x (B.covers x)
  have h₁ : ContinuousAt a p := continuousAt_marked_value A L
  have h₂ : ContinuousAt b p := continuousAt_marked_value B L
  have h₃ (V : Mat 2) : Continuous (line V) := by unfold line;fun_prop
  have hk : ContinuousAt k p :=
    (((h₃ _).continuousAt.comp h₁).mul ((h₃ _).continuousAt.comp h₂)).div
      (((h₃ _).continuousAt.comp h₁).mul ((h₃ _).continuousAt.comp h₂))
      (mul_ne_zero (line_ne S ha) (line_ne U hb))
  have hy : ∀ᶠ y in 𝓝 p, 0 < (a y).im ∧ 0 < (b y).im :=
    ((Complex.continuous_im.continuousAt.comp h₁).eventually (lt_mem_nhds ha)).and
      ((Complex.continuous_im.continuousAt.comp h₂).eventually (lt_mem_nhds hb))
  have hk' : ∀ᶠ y in 𝓝 p, k y ^ 12 = 1 := by
    have he {V W : Mat 2} (hm : Holds A B V W f x x) :
        ∀ᶠ y in 𝓝 p, form V (a y) = f (M.value y)*form W (b y) :=
      (M.eventually_point_iff x _).mpr hm
    filter_upwards [he h,he hh,hy] with y h₄ h₅ h₆
    apply root_ratio (y:=f (M.value y)*disc (b y)) (disc_ne h₆.1) (line_ne S h₆.1) (line_ne U h₆.2)
    · simpa only [form,mul_left_comm] using h₄
    simpa only [form,mul_left_comm] using h₅
  have h₄ : k p ≠ 0 := div_ne_zero (mul_ne_zero (line_ne T ha) (line_ne R hb))
    (mul_ne_zero (line_ne S ha) (line_ne U hb))
  have he : ∀ᶠ y in 𝓝 p, line T.l (a y)*line R.l (b y) = k p*line S.l (a y)*line U.l (b y) := by
    filter_upwards [root_constant hk hk',hy] with y he he'
    rw [mul_assoc]
    exact (div_eq_iff (mul_ne_zero (line_ne S he'.1) (line_ne U he'.2))).mp he
  have hn' : ¬ ∀ᶠ y in 𝓝 p, a y = a p := fun he => hn ((M.eventually_point_iff x _).mp he)
  obtain ⟨W,hW,hu⟩ := from_cross h₄ hg hn' (hy.mono fun _ he' => line_ne R he'.2) (line_ne U hb) he
  have hm : MatchGerm A B W x x := (M.eventually_point_iff x _).mp hu
  obtain ⟨D,c,hc,rfl⟩ := hm.rational hs hn hW
  exact ⟨D,hm.mono fun _ he' => he'.unscaled hc⟩

end
end ZilberPink.Legendre.CM.Node.Continuation
