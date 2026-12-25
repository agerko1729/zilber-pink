import ZilberPink.FilteredLie.Actions
import ZilberPink.Geometric.Fibers
import ZilberPink.ModelConjugation.Models
import ZilberPink.PeriodBounds.Coordinates

/-!
# Conjugate velocities on a general subvariety

In a generic chart of the target locus every direction tangent to the
polynomial ideal is realized. A plot in the inverse image thus supplies
tangent directions even for a discontinuous field automorphism.
-/

namespace ZilberPink.Coordinates.ModelConjugation
open Set Filter PrimeChart MvPolynomial HorizontalDimension
open scoped Topology
open private conjugate_differential from ZilberPink.FilteredLie.Actions
open private lift_chart from ZilberPink.PeriodBounds.Coordinates
open private analytic_eval from ZilberPink.PrimeChartGraph
noncomputable section
variable {B : ModelObj} {σ : ℂ ≃+* ℂ} {n d e : ℕ}

private theorem full_range {P : Spec n} {x : Vec n} (c : LocalChart (PrimeChart.locus P) x d)
    (hd : Module.finrank ℂ (zariskiTangent P x) ≤ d) :
    (fderiv ℂ c.g 0).toLinearMap.range = zariskiTangent P x := by
  refine Submodule.eq_of_le_of_finrank_le ?_ ?_
  · rintro _ ⟨v,rfl⟩
    refine (mem_zariskiTangent _ _ _).mpr fun p hp => ?_
    have h := (analytic_eval p _).differentiableAt.hasFDerivAt.comp 0 c.analytic.differentiableAt.hasFDerivAt
    have he : (fun t => eval (c.g t) p) =ᶠ[𝓝 0] fun _ => 0 := c.lands.mono fun _ h => h _ hp
    have hh := (h.congr_of_eventuallyEq he.symm).unique (hasFDerivAt_const (0:ℂ) 0)
    rw [c.center] at hh
    exact DFunLike.congr_fun hh v
  rw [LinearMap.finrank_range_of_inj (f := (fderiv ℂ c.g 0).toLinearMap) c.injective_fderiv]
  simpa using hd

private theorem tangent_conjugate (A : Action B σ) {Y : Subvariety B.X} {j : Fin B.n}
    (h : ∃ x ∈ (Y : Set B.X), B.M.rep x j ≠ 0) {g : Vec d → B.X}
    (hg : B.M.Plot g) (hj : B.M.rep (g 0) j ≠ 0) (hl : ∀ᶠ t in 𝓝 0, A.e (g t) ∈ (Y : Set B.X))
    (v : Vec d) : σ ∘ fderiv ℂ (B.M.chart j ∘ g) 0 v ∈
      zariskiTangent (B.M.chartPrime j Y h) (B.M.chart j (A.e (g 0))) := by
  let b := B.M.chart j ∘ g
  refine (mem_zariskiTangent _ _ _).mpr fun p hp => ?_
  let q := MvPolynomial.map σ.symm.toRingHom p
  have he (t) : σ.symm ∘ B.M.chart j (A.e (g t)) = b t := by
    rw [A.chart]
    exact funext fun _ => σ.symm_apply_apply _
  have hz : (fun t => eval (b t) q) =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [hl,hg.eventually_of_near (B.M.near_of_isOpen (B.M.isOpen_chartDomain j) hj)] with t ht hj
    have hu := (B.M.mem_chartPrime j Y h p).mp hp _ ht ((A.rep_ne _ _).mpr hj)
    rw [← he t]
    exact (MvPolynomial.map_eval σ.symm.toRingHom _ p).symm.trans (by rw [hu,map_zero])
  have ha : AnalyticAt ℂ b 0 := hg.analytic_chart hj
  have hh := (analytic_eval q _).differentiableAt.hasFDerivAt.comp 0 ha.differentiableAt.hasFDerivAt
  have hv : fderiv ℂ (fun z => eval z q) (b 0) (fderiv ℂ b 0 v) = 0 :=
    DFunLike.congr_fun ((hh.congr_of_eventuallyEq hz.symm).unique (hasFDerivAt_const (0:ℂ) 0)) v
  have ht := conjugate_differential σ.symm p (B.M.chart j (A.e (g 0))) (σ ∘ fderiv ℂ b 0 v)
  rw [he,show σ.symm ∘ (σ ∘ fderiv ℂ b 0 v) = fderiv ℂ b 0 v from funext fun _ => σ.symm_apply_apply _,hv] at ht
  exact (map_eq_zero σ.symm).mp ht.symm

/-- The plot of the target patch is arbitrary, so it can be chosen
to realize the generic nullity of a Pfaffian system. -/
theorem generic_velocity (Y : Subvariety B.X) :
    ∃ (j : Fin B.n) (O : Set B.X), IsOpen O ∧ ((Y : Set B.X) ∩ O).Nonempty ∧
    ∀ (P : Patch B Y) (x : P.piece.B.X), P.piece.val x ∈ O →
    ∀ {m : ℕ} (Q : P.piece.B.M.LocalPlot univ x m)
      {σ : ℂ ≃+* ℂ} (A : Action B σ) {k : ℕ} (g : Vec k → B.X),
      B.M.Plot g → A.e (g 0) = P.piece.val x → (∀ᶠ t in 𝓝 0, A.e (g t) ∈ (Y : Set B.X)) →
      B.M.rep (g 0) j ≠ 0 ∧ ∀ v : Vec k, ∃ w : Vec m,
        fderiv ℂ (B.M.chart j ∘ P.piece.val ∘ Q.g) 0 w = σ ∘ fderiv ℂ (B.M.chart j ∘ g) 0 v := by
  obtain ⟨j,h,_⟩ := B.M.exists_chartPrime_height Y
  obtain ⟨d,q,hq,hc⟩ := exists_tangent_chart (B.M.chartPrime j Y h)
  let D := {x | B.M.rep x j ≠ 0 → eval (B.M.chart j x) q = 0}
  have hn : ¬(Y : Set B.X) ⊆ D := fun h' => hq ((B.M.mem_chartPrime j Y h q).mpr h')
  refine ⟨j,Dᶜ,(B.M.isClosed_chart_equation j q).isOpen_compl,not_subset.mp hn,?_⟩
  intro P x hx m Q σ A k g hg he hl
  have hj : B.M.rep (P.piece.val x) j ≠ 0 := fun he => hx fun h => (h he).elim
  have ht : B.M.rep (g 0) j ≠ 0 := (A.rep_ne j _).mp (he.symm ▸ hj)
  obtain ⟨⟨c⟩,hd⟩ := hc _ (B.M.affinePiece_subset j Y h ⟨_,x.property.2,hj,rfl⟩) (fun ha => hx fun _ => ha)
  obtain ⟨T,hT⟩ := lift_chart P h x hj c
  let b := Q.q ∘ P.piece.B.M.chart Q.j ∘ T.g
  have hb₀ : b 0 = 0 := by simp only [b,Function.comp_apply,T.center,Q.origin]
  have hb : AnalyticAt ℂ b 0 := Q.analytic.comp_of_eq
    (T.plot.analytic_chart (T.center.symm ▸ (Q.recovers.self (mem_univ _)).1)) (congrArg _ T.center)
  let w := B.M.chart j ∘ P.piece.val ∘ Q.g
  have hw : AnalyticAt ℂ w 0 := (P.piece.regular.preservesPlots Q.plot).analytic_chart (by
    change B.M.rep (P.piece.val (Q.g 0)) j ≠ 0
    rwa [Q.center])
  have hrec : P.piece.B.M.Near (T.g 0) (fun y => y ∈ univ →
      P.piece.B.M.rep y Q.j ≠ 0 ∧ Q.g (Q.q (P.piece.B.M.chart Q.j y)) = y) := by
    rw [T.center]
    exact Q.recovers
  have ht' : Q.g ∘ b =ᶠ[𝓝 0] T.g :=
    (T.plot.eventually_of_near hrec).mono fun _ h => (h (mem_univ _)).2
  have hc' : w ∘ b =ᶠ[𝓝 0] c.g := (ht'.fun_comp (B.M.chart j ∘ P.piece.val)).trans hT
  refine ⟨ht,fun v => ?_⟩
  have hv := tangent_conjugate A h hg ht hl v
  rw [he] at hv
  have hv := (full_range c hd).ge hv
  obtain ⟨z,hz⟩ := hv
  have hh := hc'.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp _ (hb₀.symm ▸ hw.differentiableAt) hb.differentiableAt,hb₀] at hh
  exact ⟨fderiv ℂ b 0 z,(DFunLike.congr_fun hh z).trans hz⟩

end
end ZilberPink.Coordinates.ModelConjugation

/-!
## Differentiating regular functions in conjugate chart directions
-/

namespace ZilberPink.Coordinates.ModelConjugation
open Set Filter MvPolynomial HorizontalDimension
open scoped Topology
open private ratio_derivative ratioNum diffNum from ZilberPink.PeriodBounds.Coordinates
noncomputable section
variable {B C : ModelObj} {σ : ℂ ≃+* ℂ} {n d e : ℕ}

private theorem plot_tendsto {g : Vec d → B.X} (hg : B.M.Plot g) : Tendsto g (𝓝 0) (𝓝 (g 0)) := by
  intro U hU
  obtain ⟨O,ho,h,h₀⟩ := mem_nhds_iff.mp hU
  exact (hg.eventually_of_near (B.M.near_of_isOpen h h₀)).mono fun _ hy => ho hy

private theorem derivative_formula {f : Vec d → ℂ} {g : Vec d → Vec n} (hg : AnalyticAt ℂ g 0)
    {p q : PrimeChart.Pol n} (h : ∀ᶠ t in 𝓝 0, eval (g t) q ≠ 0 ∧ f t = eval (g t) p / eval (g t) q)
    (v : Vec d) :
    fderiv ℂ f 0 v = eval (g 0) (ratioNum (fun i => MvPolynomial.C (fderiv ℂ g 0 v i)) p q) / eval (g 0) (q^2) := by
  simpa only [one_mul] using ratio_derivative hg 1 (fun i => MvPolynomial.C (fderiv ℂ g 0 v i))
    (by simp) (by simp) p q h.self_of_nhds.1 (h.mono fun _ hy => hy.2)

theorem ratio_velocity (A : Action B σ) {g : Vec d → B.X} {k : Vec e → B.X}
    (hg : B.M.Plot g) (hk : B.M.Plot k) (he : k 0 = A.e (g 0))
    {j : Fin B.n} (hj : B.M.rep (g 0) j ≠ 0) {v : Vec d} {w : Vec e}
    (hv : fderiv ℂ (B.M.chart j ∘ k) 0 w = σ ∘ fderiv ℂ (B.M.chart j ∘ g) 0 v)
    {f : B.X → ℂ} (hf : Scalar.Ratio B f (g 0) j) (hs : ∀ x, f (A.e x) = σ (f x)) :
    fderiv ℂ (f ∘ k) 0 w = σ (fderiv ℂ (f ∘ g) 0 v) := by
  obtain ⟨p,q,h⟩ := hf
  let m := MvPolynomial.map (σ := Fin B.n) σ.toRingHom
  have hm (x : B.X) (r : PrimeChart.Pol B.n) :
      eval (B.M.chart j (A.e x)) (m r) = σ (eval (B.M.chart j x) r) := by
    rw [A.chart]
    exact (MvPolynomial.map_eval σ.toRingHom _ r).symm
  have ha : Tendsto (A.e.symm ∘ k) (𝓝 0) (𝓝 (g 0)) := by
    have hh := (A.e.symm.continuous.tendsto (k 0)).comp (plot_tendsto hk)
    rwa [he,A.e.symm_apply_apply] at hh
  have ht : ∀ᶠ t in 𝓝 0, eval (B.M.chart j (k t)) (m q) ≠ 0 ∧
      f (k t) = eval (B.M.chart j (k t)) (m p) / eval (B.M.chart j (k t)) (m q) := by
    filter_upwards [ha.eventually h] with t h
    rw [← A.e.apply_symm_apply (k t),hm,hm,hs,←map_div₀]
    exact ⟨(map_ne_zero σ).mpr h.1,congrArg σ h.2⟩
  have hj' : B.M.rep (k 0) j ≠ 0 := he.symm ▸ (A.rep_ne j _).mpr hj
  have hg' := derivative_formula (f := f ∘ g) (hg.analytic_chart hj) ((plot_tendsto hg).eventually h) v
  have hk' := derivative_formula (f := f ∘ k) (hk.analytic_chart hj') ht w
  rw [hg',hk',hv]
  have hr (a : Vec B.n) : ratioNum (fun i => MvPolynomial.C ((σ ∘ a) i)) (m p) (m q) =
      m (ratioNum (fun i => MvPolynomial.C (a i)) p q) := by
    simp only [ratioNum,diffNum,m,map_mul,map_sub,map_sum,map_C,pderiv_map,Function.comp_apply]
    rfl
  rw [hr,←map_pow m]
  simp only [Function.comp_apply,he,hm,map_div₀]

theorem map_velocity (A : Action B σ) (L : Action C σ) {f : B.X → C.X}
    (hf : B.M.RegularInCharts C.M f) (hs : ∀ x, f (A.e x) = L.e (f x))
    {g : Vec d → B.X} {k : Vec e → B.X}
    (hg : B.M.Plot g) (hk : B.M.Plot k) (he : k 0 = A.e (g 0))
    {j : Fin B.n} (hj : B.M.rep (g 0) j ≠ 0) :
    ∃ i, C.M.rep (f (g 0)) i ≠ 0 ∧ C.M.rep (f (k 0)) i ≠ 0 ∧
      ∀ (v : Vec d) (w : Vec e), fderiv ℂ (B.M.chart j ∘ k) 0 w = σ ∘ fderiv ℂ (B.M.chart j ∘ g) 0 v →
      fderiv ℂ (C.M.chart i ∘ f ∘ k) 0 w = σ ∘ fderiv ℂ (C.M.chart i ∘ f ∘ g) 0 v := by
  obtain ⟨U,i,p,q,hU,hg₀,h⟩ := hf.source_chart hj
  have hi := (h _ hg₀).2.1
  have hi' : C.M.rep (f (k 0)) i ≠ 0 := by rw [he,hs]; exact (L.rep_ne i _).mpr hi
  refine ⟨i,hi,hi',fun v w hv => funext fun b => ?_⟩
  let a := fun x => C.M.chart i (f x) b
  have hr : Scalar.Ratio B a (g 0) j :=
    ⟨p b,q b,Filter.mem_of_superset (hU.mem_nhds hg₀) fun _ hx => (h _ hx).2.2 b⟩
  have hh := ratio_velocity A hg hk he hj hv hr (fun x => by
    unfold a
    rw [hs,L.chart]
    rfl)
  change fderiv ℂ (fun t => (C.M.chart i ∘ f ∘ k) t b) 0 w =
    σ (fderiv ℂ (fun t => (C.M.chart i ∘ f ∘ g) t b) 0 v) at hh
  rw [fderiv_apply ((hf.preservesPlots hk).analytic_chart hi').differentiableAt,
    fderiv_apply ((hf.preservesPlots hg).analytic_chart hi).differentiableAt] at hh
  exact hh

end
end ZilberPink.Coordinates.ModelConjugation

/-!
## Horizontal tangent directions under a field automorphism

Only the regular coefficients and parameters need to commute with
the automorphism. The local solutions need have no such symmetry.
-/

namespace ZilberPink.Coordinates.ModelConjugation
open Filter Set HorizontalDimension
open scoped Topology Matrix.Norms.Elementwise
noncomputable section
variable {B : ModelObj} {σ : ℂ ≃+* ℂ} {n r d e l : ℕ}
  {U : B.X → B.X → Mat r} {u : Fin n → B.X → ℂ} {M : B.X → Fin n → Mat r}
  {p : B.X → Vec l}

structure Coefficients (A : Action B σ) (u : Fin n → B.X → ℂ)
    (M : B.X → Fin n → Mat r) (p : B.X → Vec l) : Prop where
  coord : ∀ i x, u i (A.e x) = σ (u i x)
  matrix : ∀ i a b x, M (A.e x) i a b = σ (M x i a b)
  param : ∀ i x, p (A.e x) i = σ (p x i)

theorem horizontal_velocity {A : Action B σ}
    (hU : Pfaffian B U u M) (hp : ScalarVec B p) (h : Coefficients A u M p)
    {g : Vec d → B.X} {k : Vec e → B.X} (hg : B.M.Plot g) (hk : B.M.Plot k)
    (he : k 0 = A.e (g 0)) (hu : ∀ᶠ t in 𝓝 0, U (g 0) (g t) = 1)
    (hpg : ∀ᶠ t in 𝓝 0, p (g t) = p (g 0))
    {j : Fin B.n} (hj : B.M.rep (g 0) j ≠ 0) {v : Vec d} {w : Vec e}
    (hv : fderiv ℂ (B.M.chart j ∘ k) 0 w = σ ∘ fderiv ℂ (B.M.chart j ∘ g) 0 v) :
    fderiv ℂ (fun t => (U (k 0) (k t),p (k t))) 0 w = 0 := by
  have hdu (i) := ratio_velocity A hg hk he hj hv ((hU.coord i).ratio hj) (h.coord i)
  have hsg := (hU.equation g hg).2.self_of_nhds v
  have hsk := (hU.equation k hk).2.self_of_nhds w
  have h₀ : U (g 0) ∘ g =ᶠ[𝓝 0] fun _ => 1 := hu
  rw [h₀.fderiv_eq,fderiv_const_apply,Function.comp_apply,hU.origin,one_mul] at hsg
  rw [Function.comp_apply,hU.origin,one_mul] at hsk
  have hz : fderiv ℂ (U (k 0) ∘ k) 0 w = 0 := by
    rw [hsk]
    ext a b
    have ht := congrArg (fun X : Mat r => σ (X a b)) hsg.symm
    simpa only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.zero_apply,
      map_sum,map_mul,map_zero,ContinuousLinearMap.zero_apply,he,h.matrix,hdu] using ht
  have hpa : AnalyticAt ℂ (p ∘ k) 0 := analyticAt_pi_iff.mpr fun i => (hp i).analytic hk
  have hz' : fderiv ℂ (p ∘ k) 0 w = 0 := by
    funext i
    have ht := ratio_velocity A hg hk he hj hv ((hp i).ratio hj) (h.param i)
    have h₁ : (fun x => p x i) ∘ g =ᶠ[𝓝 0] fun _ => p (g 0) i :=
      hpg.mono fun _ hs => congrFun hs i
    rw [h₁.fderiv_eq,fderiv_const_apply,ContinuousLinearMap.zero_apply,map_zero] at ht
    change fderiv ℂ (fun t => (p ∘ k) t i) 0 w = 0 at ht
    rw [fderiv_apply hpa.differentiableAt] at ht
    exact ht
  have hb := ((hU.equation k hk).1.differentiableAt.hasFDerivAt.prodMk hpa.differentiableAt.hasFDerivAt).fderiv
  exact (DFunLike.congr_fun hb w).trans (Prod.ext hz hz')

private def twist (σ : ℂ ≃+* ℂ) (D : Vec d →L[ℂ] Vec n) : Vec d →ₗ[ℂ] Vec n where
  toFun v := σ ∘ D (σ.symm ∘ v)
  map_add' v w := by
    have h : σ.symm ∘ (v+w) = σ.symm ∘ v + σ.symm ∘ w := funext fun i => map_add σ.symm _ _
    rw [h,map_add]
    exact funext fun i => map_add σ _ _
  map_smul' c v := by
    have h : σ.symm ∘ (c • v) = σ.symm c • (σ.symm ∘ v) := funext fun i => map_mul σ.symm _ _
    rw [h,map_smul]
    exact funext fun i => (map_mul σ _ _).trans (congrArg (· * _) (σ.apply_symm_apply c))

theorem lift_directions (σ : ℂ ≃+* ℂ) (D : Vec d →L[ℂ] Vec n) (H : Vec e →L[ℂ] Vec n)
    (K : Submodule ℂ (Vec e)) (hd : Function.Injective D)
    (hh : ∀ v, ∃ w ∈ K, H w = σ ∘ D v) :
    ∃ R : Vec d →L[ℂ] Vec e, (∀ v, R v ∈ K) ∧ Function.Injective (H.comp R) := by
  let T := twist σ D
  have ht : Function.Injective T := by
    intro v w h
    have he : D (σ.symm ∘ v) = D (σ.symm ∘ w) := funext fun i => σ.injective (congrFun h i)
    exact funext fun i => σ.symm.injective (congrFun (hd he) i)
  let G := H.toLinearMap.comp K.subtype
  have hg (v) : T v ∈ G.range := by
    obtain ⟨w,hw,he⟩ := hh (σ.symm ∘ v)
    exact ⟨⟨w,hw⟩,he⟩
  obtain ⟨s,hs⟩ := G.rangeRestrict.exists_rightInverse_of_surjective G.range_rangeRestrict
  let b := s.comp (T.codRestrict _ hg)
  let R := LinearMap.toContinuousLinearMap (K.subtype.comp b)
  have he (v) : H.comp R v = T v := by
    have h := DFunLike.congr_fun hs (⟨T v,hg v⟩ : G.range)
    exact congrArg Subtype.val h
  exact ⟨R,fun v => (b v).property,fun v w h => ht ((he v).symm.trans (h.trans (he w)))⟩

end
end ZilberPink.Coordinates.ModelConjugation
