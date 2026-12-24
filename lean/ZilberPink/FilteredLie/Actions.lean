import ZilberPink.FilteredLie.Fibers
import ZilberPink.RiemannFieldEquations

/-!
# Conjugation, period ranks and equations for relative optima
-/

/-!
## Field automorphisms preserving an affine principal open

Continuity is for the relative Zariski topology. The resulting
homeomorphism acts on subvarieties by `subvarietyAction`, preserving
their dimension by `sdim_subvarietyAction`.
-/

namespace ZilberPink.Coordinates.Descent
open AffinePrincipal Set
noncomputable section
variable {d : ℕ} {p : PrimeChart.Pol d} (σ : ℂ ≃+* ℂ)

private theorem continuous_of_conjugate (g : part p → part p) (hg : ∀ x, σ ∘ coord x = coord (g x)) :
    Continuous g := by
  let M := model p
  have he (x : part p) : σ.symm.toRingHom ∘ M.chart 0 (g x) = M.chart 0 x := by
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · change σ.symm (M.rep (g x) 0 / M.rep (g x) 0) = M.rep x 0 / M.rep x 0
      rw [div_self (nonzero p _),div_self (nonzero p _),map_one]
    change σ.symm (coord (g x) i) = coord x i
    rw [←hg x]
    exact σ.symm_apply_apply _
  apply continuous_iff_isClosed.mpr
  intro S hS
  obtain ⟨C,hC,rfl⟩ := (M.closed_iff S).mp hS
  obtain ⟨F,hF⟩ := hC.1
  have hu : g ⁻¹' (M.rep ⁻¹' C) = ⋂ f ∈ F,
      {x | M.rep x 0 ≠ 0 → MvPolynomial.eval (M.chart 0 x) (MvPolynomial.map σ.symm.toRingHom f) = 0} := by
    ext x
    rw [mem_preimage,mem_preimage,M.cone_chart (nonzero p (g x)) hC,hF]
    simp only [mem_setOf_eq,mem_iInter]
    refine forall₂_congr fun f _ => ?_
    have hh := MvPolynomial.map_eval σ.symm.toRingHom (M.chart 0 (g x)) f
    rw [he x] at hh
    rw [←hh,map_eq_zero σ.symm.toRingHom]
    exact ⟨fun h _ => h,fun h => h (nonzero p x)⟩
  rw [hu]
  exact isClosed_iInter fun f => isClosed_iInter fun _ => M.isClosed_chart_equation 0 _

variable (h : ∀ x : part p, ∃ y : part p, σ ∘ coord x = coord y)
  (h' : ∀ x : part p, ∃ y : part p, σ.symm ∘ coord x = coord y)

/-- The defining polynomial itself need not be fixed. -/
def pointAction : part p ≃ₜ part p where
  toFun x := (h x).choose
  invFun x := (h' x).choose
  left_inv x := by
    apply vec_injective p
    change coord (h' (h x).choose).choose = coord x
    rw [←(h' _).choose_spec,←(h x).choose_spec]
    exact funext fun _ => σ.symm_apply_apply _
  right_inv x := by
    apply vec_injective p
    change coord (h (h' x).choose).choose = coord x
    rw [←(h _).choose_spec,←(h' x).choose_spec]
    exact funext fun _ => σ.apply_symm_apply _
  continuous_toFun := continuous_of_conjugate σ _ fun x => (h x).choose_spec
  continuous_invFun := continuous_of_conjugate σ.symm _ fun x => (h' x).choose_spec

theorem coord_pointAction (x : part p) : σ ∘ coord x = coord (pointAction σ h h' x) := (h x).choose_spec

theorem pointAction_symm : pointAction σ.symm h' h = (pointAction σ h h').symm :=
  Homeomorph.ext fun _ => rfl

end
end ZilberPink.Coordinates.Descent

/-!
## Tangents on the open chart of an affine prime

Adjoining a free coordinate increases tangent dimension by
at most one. At a simple root the projection forgetting the
first coordinate is injective on tangent vectors.
-/

namespace ZilberPink.PrimeChart
open Coordinates MvPolynomial Module
open private embed eval_embed from ZilberPink.PrimeChartOpen
noncomputable section

variable {n : ℕ} (P : Spec (n+1)) (x : Vec (n+1))

private def tangentTail : zariskiTangent P x →ₗ[ℂ] zariskiTangent (tail P) (Fin.tail x) := by
  let L : Vec (n+1) →L[ℂ] Vec n := Precision.Locus.selectMap Fin.succ
  refine (L.toLinearMap.domRestrict (zariskiTangent P x)).codRestrict _ fun v => ?_
  refine (mem_zariskiTangent _ _ _).mpr fun q hq => ?_
  have h := (mem_zariskiTangent _ _ _).mp v.property (embed q) hq
  let f := fun w : Vec n => eval w q
  have hf : AnalyticAt ℂ f (L x) := AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp analyticAt_id) q
  have he : (fun w => eval w (embed q)) = f ∘ L := funext fun _ => eval_embed _ _
  rw [he,fderiv_comp _ hf.differentiableAt L.differentiableAt,L.fderiv] at h
  exact h

private theorem finrank_le_tail_add_one :
    finrank ℂ (zariskiTangent P x) ≤ finrank ℂ (zariskiTangent (tail P) (Fin.tail x)) + 1 := by
  let L : zariskiTangent P x →ₗ[ℂ] ℂ := (LinearMap.proj 0).comp (zariskiTangent P x).subtype
  have hi : Function.Injective ((tangentTail P x).prod L) := by
    intro v w h
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact congrArg Prod.snd h
    exact congrArg (fun t => t.1.val j) h
  simpa only [finrank_prod,finrank_self] using LinearMap.finrank_le_finrank_of_injective hi

private theorem finrank_le_tail_of_simple (f : Polynomial (Pol n))
    (hf : (finSuccEquiv ℂ n).symm f ∈ P.asIdeal) (hd : f.derivative.eval₂ (eval (Fin.tail x)) (x 0) ≠ 0) :
    finrank ℂ (zariskiTangent P x) ≤ finrank ℂ (zariskiTangent (tail P) (Fin.tail x)) := by
  apply LinearMap.finrank_le_finrank_of_injective (f := tangentTail P x)
  refine (injective_iff_map_eq_zero _).mpr fun v hv => ?_
  have ht : Fin.tail v.val = 0 := congrArg Subtype.val hv
  let u := fun t : ℂ => x + t • v.val
  have hu : HasDerivAt u v.val 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℂ)).smul_const v.val).const_add x
  let F := fun w => eval w ((finSuccEquiv ℂ n).symm f)
  have ha : AnalyticAt ℂ F x := AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp analyticAt_id) _
  have h := ha.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hu (by simp [u])
  have hz : fderiv ℂ F x v.val = 0 := (mem_zariskiTangent _ _ _).mp v.property _ hf
  let g := f.map (eval (Fin.tail x))
  have he : F ∘ u = fun t => g.eval (x 0 + t * v.val 0) := by
    funext t
    have hh : u t = Fin.cons (x 0 + t * v.val 0) (Fin.tail x) := by
      rw [←Fin.cons_self_tail (u t)]
      change (Fin.cons _ (Fin.tail x + t • Fin.tail v.val) : Vec (n+1)) = _
      rw [ht,smul_zero,add_zero]
      rfl
    simp only [F,Function.comp_apply,hh,eval_cons,Polynomial.eval₂_eq_eval_map,g]
  rw [he,hz] at h
  have hg : HasDerivAt (fun t : ℂ => x 0 + t * v.val 0) (v.val 0) 0 := by
    simpa only [one_mul] using ((hasDerivAt_id' (0 : ℂ)).mul_const (v.val 0)).const_add (x 0)
  have hd' := (g.hasDerivAt (x 0 + 0 * v.val 0)).comp 0 hg
  have hh := hd'.unique h
  simp only [zero_mul,add_zero,g,Polynomial.derivative_map,Polynomial.eval_map] at hh
  apply Subtype.ext
  exact funext fun i => Fin.cases ((mul_eq_zero.mp hh).resolve_left hd) (congrFun ht) i

/-- The number of chart parameters bounds the Zariski tangent
dimension away from the zero set of one polynomial. -/
theorem exists_tangent_chart (P : Spec n) :
    ∃ (d : ℕ) (q : Pol n), q ∉ P.asIdeal ∧ ∀ x ∈ locus P, eval x q ≠ 0 →
      Nonempty (LocalChart (locus P) x d) ∧ finrank ℂ (zariskiTangent P x) ≤ d := by
  induction n with
  | zero =>
    refine ⟨0,1,P.isPrime.one_notMem,fun x hx _ => ⟨⟨LocalChart.empty hx⟩,?_⟩⟩
    simpa using (zariskiTangent P x).finrank_le
  | succ n ih =>
    obtain ⟨d,q,hq,hc⟩ := ih (tail P)
    have hqe : embed q ∉ P.asIdeal := hq
    rcases step P with h | ⟨f,hf,hl,hd,he⟩
    · refine ⟨d+1,embed q,hqe,?_⟩
      intro x hx hn
      rw [eval_embed] at hn
      obtain ⟨⟨c⟩,hb⟩ := hc _ (mem_tail hx) hn
      refine ⟨?_,(finrank_le_tail_add_one P x).trans (Nat.add_le_add_right hb 1)⟩
      rw [←Fin.cons_self_tail x]
      exact ⟨c.withFree fun w y => ⟨fun hy => mem_tail (P := P) (y := Fin.cons w y) hy,h w y⟩⟩
    let r := (finSuccEquiv ℂ n).symm f.derivative
    refine ⟨d,embed q * embed f.leadingCoeff * r,?_,?_⟩
    · intro hm
      exact hqe ((P.isPrime.mem_or_mem ((P.isPrime.mem_or_mem hm).resolve_right hd)).resolve_right hl)
    intro x hx hn
    simp only [map_mul,eval_embed,mul_ne_zero_iff] at hn
    obtain ⟨⟨c⟩,hb⟩ := hc _ (mem_tail hx) hn.1.1
    have hd' : f.derivative.eval₂ (eval (Fin.tail x)) (x 0) ≠ 0 := by
      rw [←eval_cons,Fin.cons_self_tail]
      exact hn.2
    refine ⟨?_,(finrank_le_tail_of_simple P x f hf hd').trans hb⟩
    rw [←Fin.cons_self_tail x]
    exact chart_of_root P f hf he c (by rwa [Fin.cons_self_tail]) hn.1.2 hd'

end
end ZilberPink.PrimeChart

/-!
## Transport of plot tangents at generic points

Conjugating the polynomial equations of a subvariety transports
their linearizations. On a dense open of the target these kernels
are exactly the directions realized by a local immersed plot.
-/

namespace ZilberPink.Coordinates.Descent
open AffinePrincipal Set Filter PrimeChart MvPolynomial
open scoped Topology
noncomputable section
variable {d n : ℕ} {p : Pol d}

private theorem conjugate_differential (σ : ℂ ≃+* ℂ) (f : Pol n) (x v : Vec n) :
    fderiv ℂ (fun z => eval z (MvPolynomial.map σ.toRingHom f)) (σ ∘ x) (σ ∘ v) =
      σ (fderiv ℂ (fun z => eval z f) x v) := by
  rw [Precision.Locus.differential,Precision.Locus.differential]
  simp only [dotProduct,Precision.Locus.gradient,pderiv_map,map_sum,map_mul,Function.comp_apply]
  exact Finset.sum_congr rfl fun i _ => congrArg (· * σ (v i))
    (MvPolynomial.map_eval σ.toRingHom x (pderiv i f)).symm

private theorem exists_chart_zero (Y : Subvariety (part p)) :
    ∃ x ∈ (Y : Set (part p)), (model p).rep x 0 ≠ 0 := by
  obtain ⟨x,hx⟩ := Y.isIrreducible.1
  exact ⟨x,hx,nonzero p x⟩

private def primeAtZero (Y : Subvariety (part p)) := (model p).chartPrime 0 Y (exists_chart_zero Y)

private theorem plot_tangent {Y : Subvariety (part p)} {u : Vec n → part p} {x : part p} (h₀ : u 0 = x)
    (hu : (model p).Plot u) (hl : ∀ᶠ t in 𝓝 0, u t ∈ (Y : Set (part p))) (v : Vec n) :
    fderiv ℂ ((model p).chart 0 ∘ u) 0 v ∈ zariskiTangent (primeAtZero Y) ((model p).chart 0 x) := by
  refine (mem_zariskiTangent _ _ _).mpr fun q hq => ?_
  let g := (model p).chart 0 ∘ u
  let f := fun z => eval z q
  have he : f ∘ g =ᶠ[𝓝 0] fun _ => 0 :=
    hl.mono fun t ht => ((model p).mem_chartPrime 0 Y _ q).mp hq _ ht (nonzero p (u t))
  have ha : AnalyticAt ℂ f (g 0) := AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp analyticAt_id) q
  have hb : AnalyticAt ℂ g 0 := hu.analytic_chart (nonzero p _)
  have hh := he.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp _ ha.differentiableAt hb.differentiableAt,show g 0 = _ from congrArg ((model p).chart 0) h₀,
    fderiv_const_apply] at hh
  exact DFunLike.congr_fun hh v

private theorem generic_range (Y : Subvariety (part p)) :
    ∃ D : Set (part p), IsClosed D ∧ ¬ (Y : Set (part p)) ⊆ D ∧ ∀ x ∈ (Y : Set (part p)), x ∉ D →
      ∃ (m : ℕ) (L : (model p).ImmersedPlot Y x m), (fderiv ℂ ((model p).chart 0 ∘ L.g) 0).toLinearMap.range =
        zariskiTangent (primeAtZero Y) ((model p).chart 0 x) := by
  let M := model p
  obtain ⟨m,q,hq,h⟩ := exists_tangent_chart (primeAtZero Y)
  let D := {x | M.rep x 0 ≠ 0 → eval (M.chart 0 x) q = 0}
  refine ⟨D,M.isClosed_chart_equation 0 q,fun hd => hq ((M.mem_chartPrime 0 Y _ q).mpr hd),?_⟩
  intro x hx hn
  have hj := nonzero p x
  obtain ⟨⟨c⟩,hd⟩ := h _ (M.affinePiece_subset 0 Y _ ⟨x,hx,hj,rfl⟩) (fun he => hn fun _ => he)
  obtain ⟨L⟩ := M.immersedPlot_of_chart hj c
  refine ⟨m,L,Submodule.eq_of_le_of_finrank_le ?_ ?_⟩
  · rintro _ ⟨v,rfl⟩
    exact plot_tangent L.center L.plot L.lands v
  rw [LinearMap.finrank_range_of_inj (f := (fderiv ℂ ((model p).chart 0 ∘ L.g) 0).toLinearMap) (L.injective_chart hj)]
  simpa using hd

private theorem coord_derivative {u : Vec n → part p} (hu : (model p).Plot u) (v : Vec n) :
    fderiv ℂ (coord ∘ u) 0 v = Fin.tail (fderiv ℂ ((model p).chart 0 ∘ u) 0 v) := by
  let P : Vec (d+1) →L[ℂ] Vec d := Precision.Locus.selectMap Fin.succ
  have ha := hu.analytic_chart (nonzero p (u 0))
  change fderiv ℂ (P ∘ ((model p).chart 0 ∘ u)) 0 v = _
  rw [fderiv_comp _ P.differentiableAt ha.differentiableAt,P.fderiv]
  rfl

variable (σ : ℂ ≃+* ℂ) (s : part p ≃ₜ part p) (hs : ∀ x, σ ∘ coord x = coord (s x))
    (Y : Subvariety (part p))

include hs in
private theorem tangent_conjugate (x : part p) {v : Vec (d+1)}
    (hv : v ∈ zariskiTangent (primeAtZero Y) ((model p).chart 0 x)) :
    σ ∘ v ∈ zariskiTangent (primeAtZero (subvarietyAction s Y)) ((model p).chart 0 (s x)) := by
  let M := model p
  have he (y) : σ.symm ∘ M.chart 0 (s y) = M.chart 0 y := by
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · change σ.symm (M.rep (s y) 0 / M.rep (s y) 0) = M.rep y 0 / M.rep y 0
      rw [div_self (nonzero p _),div_self (nonzero p _),map_one]
    change σ.symm (coord (s y) i) = coord y i
    rw [←hs]
    exact σ.symm_apply_apply _
  refine (mem_zariskiTangent _ _ _).mpr fun f hf => ?_
  have hf' : MvPolynomial.map σ.symm.toRingHom f ∈ (primeAtZero Y).asIdeal := by
    refine (M.mem_chartPrime 0 Y _ _).mpr fun y hy _ => ?_
    have h := (M.mem_chartPrime 0 (subvarietyAction s Y) _ f).mp hf (s y) ⟨y,hy,rfl⟩ (nonzero p _)
    have hh := MvPolynomial.map_eval σ.symm.toRingHom (M.chart 0 (s y)) f
    rw [show σ.symm.toRingHom ∘ M.chart 0 (s y) = _ from he y,h,map_zero] at hh
    exact hh.symm
  have ht := conjugate_differential σ.symm f (M.chart 0 (s x)) (σ ∘ v)
  have hv' : σ.symm ∘ (σ ∘ v) = v := funext fun _ => σ.symm_apply_apply _
  rw [he,hv',(mem_zariskiTangent _ _ _).mp hv _ hf'] at ht
  exact (map_eq_zero σ.symm).mp ht.symm

include hs in
/-- On a relatively dense Zariski open, one target plot realizes
the conjugate of every source plot velocity. -/
theorem generic_tangent_action :
    ∃ D : Set (part p), IsClosed D ∧ ¬ (Y : Set (part p)) ⊆ D ∧
      ∀ x ∈ (Y : Set (part p)), x ∉ D →
      ∃ (m : ℕ) (L : (model p).ImmersedPlot (subvarietyAction s Y) (s x) m),
        ∀ (n : ℕ) (u : Vec n → part p), u 0 = x → (model p).Plot u →
        (∀ᶠ t in 𝓝 0, u t ∈ (Y : Set (part p))) → ∀ v : Vec n, ∃ w : Vec m,
          σ ∘ (fderiv ℂ (coord ∘ u) 0 v) = fderiv ℂ (coord ∘ L.g) 0 w := by
  obtain ⟨D,hD,hn,hp⟩ := generic_range (subvarietyAction s Y)
  refine ⟨s ⁻¹' D,hD.preimage s.continuous,fun h => hn (image_subset_iff.mpr h),?_⟩
  intro x hx hxD
  obtain ⟨m,L,hL⟩ := hp _ ⟨x,hx,rfl⟩ hxD
  refine ⟨m,L,fun n u h₀ hu hl v => ?_⟩
  have ht := tangent_conjugate σ s hs Y x (plot_tangent h₀ hu hl v)
  rw [←hL] at ht
  obtain ⟨w,hw⟩ := ht
  refine ⟨w,?_⟩
  rw [coord_derivative hu,coord_derivative L.plot]
  exact congrArg Fin.tail hw.symm

end
end ZilberPink.Coordinates.Descent

/-! Fiberwise comparisons over a subfield of ℂ. Forward and reverse
witnesses need not come from a common frame or be mutual inverses. -/

namespace ZilberPink.Coordinates
open AffinePrincipal GradingProjector FlagJets Module
noncomputable section
variable {d r : ℕ} {p : PrimeChart.Pol d} {hp : p ≠ 0}
    {σ : ℂ ≃+* ℂ} {x y : part p} {E : Mat r}

theorem FlagJets.Recenter.Generic.Matches.flags {V : Variation (model p) r}
    (h : Recenter.Generic.Matches V x V y σ E) (q : ℤ) :
    step V.label (E * (V.H x x).map σ) q = step V.label (V.H y y) q := by
  obtain ⟨F,hF⟩ := exists_normalized V x (V.polarized x x (V.covers x)).basis (fun _ => rfl)
  obtain ⟨G,hG,_⟩ := h _ F hF
  simpa only [hG.zero,mul_one,shift_zero] using hG.flags.self_of_nhds.2.2 q

namespace Descent

/-- All parameter conjugates admit jet comparisons for which the carried
point Lie space is rational in the target marking. -/
def RationalJetComparisons (V : Variation (obj p hp).M r) (K : IntermediateField ℚ ℂ) : Prop :=
  ∀ σ : ℂ ≃+* ℂ, (∀ c ∈ K, σ c = c) → ∀ x : part p, ∃ (y : part p) (E : Mat r),
    σ ∘ coord x = coord y ∧ E.det ≠ 0 ∧ Recenter.Generic.Matches V x V y σ E ∧
      RationalSpace (carried E (V.pointLieSpace x))

namespace RationalJetComparisons
variable {V : Variation (obj p hp).M r} {K : IntermediateField ℚ ℂ}
    (h : RationalJetComparisons (hp := hp) V K) (hc : ∀ c ∈ K, σ c = c) (he : σ ∘ coord x = coord y)
include h hc he

theorem comparison : ∃ E : Mat r, E.det ≠ 0 ∧ Recenter.Generic.Matches V x V y σ E ∧
    RationalSpace (carried E (V.pointLieSpace x)) := by
  obtain ⟨z,E,hz,ht⟩ := h σ hc x
  have eq : z = y := vec_injective p (hz.symm.trans he)
  exact ⟨E,eq ▸ ht⟩

private theorem bounds : V.pointOrbitRank y ≤ V.pointOrbitRank x ∧
    finrank ℂ (V.pointLieSpace y) ≤ finrank ℂ (V.pointLieSpace x) := by
  obtain ⟨E,hd,hm,hr⟩ := h.comparison hc he
  have hl := pointLieSpace_le_of_carried (B := obj p hp) hd hm.flags hr
  exact ⟨pointRank_le_of_carried (B := obj p hp) hd hm.flags hr,
    (Submodule.finrank_mono hl).trans_eq (finrank_carried hd _)⟩

private theorem reverse_bounds : V.pointOrbitRank x ≤ V.pointOrbitRank y ∧
    finrank ℂ (V.pointLieSpace x) ≤ finrank ℂ (V.pointLieSpace y) := by
  apply h.bounds (σ := σ.symm)
  · exact fun c hk => σ.injective ((σ.apply_symm_apply c).trans (hc c hk).symm)
  rw [←he]
  exact funext fun _ => σ.symm_apply_apply _

theorem rank_eq : V.pointOrbitRank x = V.pointOrbitRank y :=
  le_antisymm (h.reverse_bounds hc he).1 (h.bounds hc he).1

theorem group_eq : finrank ℂ (V.pointLieSpace x) = finrank ℂ (V.pointLieSpace y) :=
  le_antisymm (h.reverse_bounds hc he).2 (h.bounds hc he).2

/-- Exact transport holds for any valid comparison, even if the reverse
witness was chosen independently. -/
theorem equalities (hd : E.det ≠ 0) (hm : Recenter.Generic.Matches V x V y σ E)
    (hr : RationalSpace (carried E (V.pointLieSpace x))) :
    pointGroup V.weight V.label (V.H y y) = carriedGroup E (pointGroup V.weight V.label (V.H x x)) ∧
      V.pointLieSpace y = carried E (V.pointLieSpace x) :=
  pointGroup_eq_of_carried (B := obj p hp) hd hm.flags hr (h.reverse_bounds hc he).2

end RationalJetComparisons
end Descent
end
end ZilberPink.Coordinates

/-!
## Conjugation of subvarieties and period dimensions

Compare the first directional jets of normalized flags. At a
generic point, conjugate tangent vectors are realized on a single
plot of the image subvariety. A maximal period rank can be tested
there without applying a field automorphism to an analytic limit.

When the transported point Lie spaces are rational, the same
Zariski homeomorphism preserves both defects, specialness and
optimality relative to any input.
-/

namespace ZilberPink.Coordinates.Descent
open Matrix Module AffinePrincipal Filter FlagJets Set
open scoped Topology
noncomputable section

variable {d r k : ℕ} {p : PrimeChart.Pol d} {hp : p ≠ 0}
    {V : Variation (obj p hp).M r} {x : part p} {u : Vec k → part p}
    {B : Mat r} {F : Vec d → Mat r}

private theorem first_jet (ha : ∀ i j, AnalyticAt ℂ (fun t => F t i j) 0)
    (v : Vec d) (i j : Fin r) : rayJet F v i j 1 = tangent F v i j := by
  have hd : HasDerivAt (fun t : ℂ => t • v) v 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0 : ℂ)).smul_const v
  have ht : HasFDerivAt (fun t => F t i j) (fderiv ℂ (fun t => F t i j) 0) ((0 : ℂ) • v) := by
    rw [zero_smul]
    exact (ha i j).differentiableAt.hasFDerivAt
  rw [rayJet, iteratedDeriv_one]
  exact (ht.comp_hasDerivAt 0 hd).deriv

/-- Pull back a normalized frame to any plot. Its flag differential
is the first directional jet evaluated on the affine velocity. -/
private theorem plot_jets (h : Normalized V x B F) (hu : (model p).Plot u) (hx : u 0 = x) :
    ∃ A : Vec k → Mat r, (∀ i j, AnalyticAt ℂ (fun t => A t i j) 0) ∧
      (∀ᶠ t in 𝓝 0, (A t).det ≠ 0 ∧ ∀ q, step V.label (A t) q = step V.label (V.H x (u t)) q) ∧
      ∀ v ij, flagDerivative V.label A v ij =
        rayJet F (fderiv ℂ (coord ∘ u) 0 v) ij.val.1 ij.val.2 1 := by
  let b := fun t => coord (u t) - coord x
  have hu' : AnalyticAt ℂ (coord ∘ u) 0 :=
    analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mp (hu.analytic_chart (nonzero p (u 0))) i.succ
  have hb : AnalyticAt ℂ b 0 := hu'.sub analyticAt_const
  have h₀ : b 0 = 0 := by simp [b, hx]
  let C := fun _ : Vec k => B
  have hC : ∀ i j, AnalyticAt ℂ (fun t => C t i j) 0 := fun _ _ => analyticAt_const
  have hF : ∀ i j, AnalyticAt ℂ (fun t => F (b t) i j) 0 :=
    fun i j => (h.analytic i j).comp_of_eq hb h₀
  let A := fun t => C t * F (b t)
  refine ⟨A, analytic_mul_frame hC hF, ?_, ?_⟩
  · have ht : Tendsto b (𝓝 0) (𝓝 0) := h₀ ▸ hb.continuousAt.tendsto
    filter_upwards [ht.eventually h.flags] with t hs
    refine ⟨by rw [show A t = B * F (b t) from rfl, det_mul]; exact mul_ne_zero h.basis hs.1, ?_⟩
    have he : shift x (b t) = u t := pointAt_coord x (u t)
    exact he ▸ hs.2.2
  intro v ij
  have ha : A 0 = B := by simp [A, C, h₀, h.zero]
  have hc : tangent C v = 0 := by ext i j; simp [tangent, C]
  have ht : tangent A v = B * tangent F (fderiv ℂ (coord ∘ u) 0 v) := by
    change tangent (fun t => C t * (F ∘ b) t) v = _
    rw [tangent_mul_frame hC (B := F ∘ b) hF, hc, zero_mul, add_zero,
      tangent_comp_analytic h.analytic hb h₀, show fderiv ℂ b 0 = _ from fderiv_sub_const _]
    rfl
  change ((A 0)⁻¹ * tangent A v) ij.val.1 ij.val.2 = _
  rw [ha, ht, nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr h.basis), first_jet h.analytic]

private theorem finrank_le_conjugate {ι : Type} [Fintype ι] (σ : ℂ ≃+* ℂ)
    (P Q : Submodule ℂ (ι → ℂ)) (h : ∀ v ∈ P, σ ∘ v ∈ Q) : finrank ℂ P ≤ finrank ℂ Q := by
  let f : P →+ Q := {
    toFun v := ⟨σ ∘ v.val, h v.val v.property⟩
    map_add' v w := Subtype.ext (funext fun i => map_add σ (v.val i) (w.val i))
    map_zero' := Subtype.ext (funext fun _ => map_zero σ) }
  have hi : Function.Injective f := fun v w he =>
    Subtype.ext (funext fun i => σ.injective (congrArg (fun u : Q => u.val i) he))
  have hr : Module.rank ℂ P ≤ Module.rank ℂ Q :=
    rank_le_of_surjective_injective σ f σ.surjective hi fun c v =>
      Subtype.ext (funext fun i => map_mul σ c (v.val i))
  exact Cardinal.toNat_le_toNat hr (Module.rank_lt_aleph0 ℂ Q)

open Recenter.Generic
variable {σ : ℂ ≃+* ℂ}

/-- Inclusion of affine tangent images suffices for one rank inequality. -/
private theorem plot_rank_le {m n : ℕ} {x y i : (obj p hp).X}
    {Y Z : Subvariety (obj p hp).X}
    {E : Mat r} (h : Matches V x V y σ E)
    (A : (model p).ImmersedPlot Y x m) (L : (model p).ImmersedPlot Z y n)
    (ht : ∀ v : Vec m, ∃ w : Vec n, σ ∘ (fderiv ℂ (coord ∘ A.g) 0 v) = fderiv ℂ (coord ∘ L.g) 0 w)
    {P : Vec m → Mat r} (hi : x ∈ V.patch i) (hP : HorizontalFrame V.label (V.H i ∘ A.g) P) :
    (flagRank V.label P : ℤ) ≤ V.data.p Z := by
  obtain ⟨F, hF⟩ := exists_normalized V x (V.polarized x x (V.covers x)).basis (fun _ => rfl)
  obtain ⟨G, hG, hjet⟩ := h _ _ hF
  obtain ⟨M, hM, hm, h₁⟩ := plot_jets hF A.plot A.center
  obtain ⟨N, hN, hn, h₂⟩ := plot_jets hG L.plot L.center
  have hx : A.g 0 ∈ V.patch x := A.center.symm ▸ V.covers x
  obtain ⟨C, hC⟩ := V.transversality x m A.g A.plot (A.plot.eventually_of_near (V.openPatch _ _ hx))
  have hk : flagKernel V.label P = flagKernel V.label M :=
    (V.chart_flagKernel A.plot hx (A.center.symm ▸ hi) hP hC).trans
      (flagKernel_eq hC.analytic hC.flags.self_of_nhds.1 hM hm.self_of_nhds.1
        ((hC.flags.and hm).mono fun _ hh q => (hh.1.2 q).trans (hh.2.2 q).symm))
  rw [flagRank_eq_of_flagKernel_eq hP.flags.self_of_nhds.1 hm.self_of_nhds.1 hk]
  have hh : flagRank V.label M ≤ flagRank V.label N := by
    apply finrank_le_conjugate σ
    rintro _ ⟨v, rfl⟩
    obtain ⟨w, hw⟩ := ht v
    refine ⟨w, funext fun ij => ?_⟩
    rw [Function.comp_apply, h₂, h₁, hjet, hw]
  exact (Int.ofNat_le.mpr hh).trans
    (V.adapted_flagRank_le_period L.plot L.lands (L.center.symm ▸ V.covers y) hN hn)

section
variable (hf : ∀ x : part p, ∃ y : part p, σ ∘ coord x = coord y)
    (hb : ∀ x : part p, ∃ y : part p, σ.symm ∘ coord x = coord y)
local notation "s" => pointAction σ hf hb

private theorem period_action_le (Y : Subvariety (obj p hp).X)
    (h : ∀ x y, σ ∘ coord x = coord y → ∃ E, Matches V x V y σ E) :
    V.data.p Y ≤ V.data.p (subvarietyAction s Y) := by
  obtain ⟨D, hD, hn, ht⟩ := generic_tangent_action σ s (coord_pointAction σ hf hb) Y
  obtain ⟨x, A, i, P, hx, hxd, hi, hP, hr⟩ := V.exists_period_submersion (obj p hp).smooth hD hn
  obtain ⟨m, L, hL⟩ := ht x hx hxd
  obtain ⟨E, hE⟩ := h x (s x) (coord_pointAction σ hf hb x)
  rw [←hr]
  exact plot_rank_le hE A L (hL _ A.g A.center A.plot A.lands) hi hP

/-- The matrices may vary from point to point and need not preserve
the rational Lie spaces. Comparison in both directions suffices. -/
theorem period_action_of_jets (Y : Subvariety (obj p hp).X)
    (h : ∀ x y, σ ∘ coord x = coord y → ∃ E, Matches V x V y σ E)
    (h' : ∀ x y, σ.symm ∘ coord x = coord y → ∃ E, Matches V x V y σ.symm E) :
    V.data.p (subvarietyAction s Y) = V.data.p Y := by
  refine le_antisymm ?_ (period_action_le hf hb Y h)
  have hi := period_action_le hb hf (subvarietyAction s Y) h'
  rw [pointAction_symm] at hi
  exact hi.trans_eq (congrArg V.data.p ((subvarietyAction s).symm_apply_apply Y))

end

private theorem optima_image {X : Type} [TopologicalSpace X]
    (s : X ≃ₜ X) (A : Set X) {e : Subvariety X → ℤ}
    (he : ∀ Y, e (subvarietyAction s Y) = e Y) :
    subvarietyAction s '' optima e (inside A) = optima e (inside (s '' A)) := by
  let S := subvarietyAction s
  have hi (Y : Subvariety X) : S Y ∈ inside (s '' A) ↔ Y ∈ inside A :=
    image_subset_image_iff s.injective
  ext Y
  obtain ⟨Y, rfl⟩ := S.surjective Y
  rw [S.injective.mem_set_image]
  symm
  change (S Y ∈ inside (s '' A) ∧ ∀ Z ∈ inside (s '' A), S Y < Z → e (S Y) < e Z) ↔ _
  rw [hi, S.surjective.forall]
  simp only [hi, S.lt_iff_lt, show ∀ Y, e (S Y) = e Y from he]
  rfl

namespace ZariskiPresentation
open private Fixed.symm from ZilberPink.FilteredLie.Fibers

variable {J : PlaneVariation.Operation r} (T : ZariskiPresentation (hp := hp) V J)
    (hs : T.Fixed σ)
    (hf : ∀ x : part p, ∃ y : part p, σ ∘ coord x = coord y)
    (hb : ∀ x : part p, ∃ y : part p, σ.symm ∘ coord x = coord y)
local notation "s" => pointAction σ hf hb
include hs

/-- A presentation gives period comparison without a rationality test. -/
theorem period_action (Y : Subvariety (obj p hp).X) :
    V.data.p (subvarietyAction s Y) = V.data.p Y :=
  period_action_of_jets hf hb Y (fun _ _ he => ⟨_, T.transport_jets hs he⟩)
    (fun _ _ he => ⟨_, T.transport_jets (Fixed.symm hs) he⟩)

variable {T}

theorem RationalTransport.optima_action (h : T.RationalTransport) (A : Set (obj p hp).X) :
    subvarietyAction s '' optima V.data.e (inside A) = optima V.data.e (inside (s '' A)) :=
  optima_image s A fun Y => congrArg₂ (· - ·)
    (V.domain_action_eq s (fun x => (h.rank_eq hs (coord_pointAction σ hf hb x)).symm) Y)
    (sdim_subvarietyAction s Y)

end ZariskiPresentation

namespace RationalJetComparisons
variable {K : IntermediateField ℚ ℂ} (h : RationalJetComparisons (hp := hp) V K)
    (hc : ∀ c ∈ K, σ c = c)
    (hf : ∀ x : part p, ∃ y : part p, σ ∘ coord x = coord y)
    (hb : ∀ x : part p, ∃ y : part p, σ.symm ∘ coord x = coord y)
local notation "s" => pointAction σ hf hb
include h hc

theorem period_action (Y : Subvariety (obj p hp).X) :
    V.data.p (subvarietyAction s Y) = V.data.p Y := by
  have he (τ : ℂ ≃+* ℂ) (ht : ∀ c ∈ K, τ c = c) (x y : part p) (hy : τ ∘ coord x = coord y) :
      ∃ E, Matches V x V y τ E := by
    obtain ⟨E, _, hm, _⟩ := h.comparison ht hy
    exact ⟨E, hm⟩
  exact period_action_of_jets hf hb Y (he σ hc)
    (he σ.symm fun c h' => σ.injective ((σ.apply_symm_apply c).trans (hc c h').symm))

theorem domain_action (Y : Subvariety (obj p hp).X) :
    V.data.a (subvarietyAction s Y) = V.data.a Y :=
  V.domain_action_eq s (fun x => (h.rank_eq hc (coord_pointAction σ hf hb x)).symm) Y

theorem group_action (Y : Subvariety (obj p hp).X) :
    V.data.g (subvarietyAction s Y) = V.data.g Y := by
  let g x := finrank ℂ (V.pointLieSpace x)
  have hg : g ∘ s = g := funext fun x => (h.group_eq hc (coord_pointAction σ hf hb x)).symm
  have hh := V.group_isGreatest (subvarietyAction s Y)
  change IsGreatest (g '' s '' (Y : Set (obj p hp).X)) _ at hh
  rw [←image_comp, hg] at hh
  exact hh.unique (V.group_isGreatest Y)

theorem source_defect_action (Y : Subvariety (obj p hp).X) :
    V.data.e (subvarietyAction s Y) = V.data.e Y :=
  congrArg₂ (· - ·) (h.domain_action hc hf hb Y) (sdim_subvarietyAction s Y)

theorem special_action : subvarietyAction s '' V.data.special = V.data.special := by
  let S := subvarietyAction s
  ext Y
  obtain ⟨Y, rfl⟩ := S.surjective Y
  rw [S.injective.mem_set_image]
  symm
  change (∀ Z, S Y < Z → V.data.g Z ≠ V.data.g (S Y)) ↔ _
  rw [S.surjective.forall]
  simp only [S, OrderIso.lt_iff_lt, h.group_action hc hf hb]
  rfl

theorem period_defect_action (Y : Subvariety (obj p hp).X) :
    V.data.δ (subvarietyAction s Y) = V.data.δ Y :=
  congrArg₂ (· - ·) (h.domain_action hc hf hb Y) (h.period_action hc hf hb Y)

/-- The input can be arbitrary and can move under the automorphism. -/
theorem optima_action (A : Set (obj p hp).X) :
    subvarietyAction s '' optima V.data.e (inside A) = optima V.data.e (inside (s '' A)) :=
  optima_image s A (h.source_defect_action hc hf hb)

theorem period_optima_action (A : Set (obj p hp).X) :
    subvarietyAction s '' optima V.data.δ (inside A) = optima V.data.δ (inside (s '' A)) :=
  optima_image s A (h.period_defect_action hc hf hb)

/-- Invariance of the strict period-dimension test for atypicality.
This test does not include the singular period image. -/
theorem numerical_action : subvarietyAction s '' V.data.numerical = V.data.numerical := by
  let S := subvarietyAction s
  ext Y
  obtain ⟨Y, rfl⟩ := S.surjective Y
  rw [S.injective.mem_set_image]
  have ht : S Y ∈ V.data.special ↔ Y ∈ V.data.special := by
    nth_rw 1 [← h.special_action hc hf hb]
    exact S.injective.mem_set_image
  change (Y ∈ V.data.special ∧ V.data.δ Y < _) ↔ (S Y ∈ V.data.special ∧ V.data.δ (S Y) < _)
  rw [ht, h.period_defect_action hc hf hb]

end RationalJetComparisons
end
end ZilberPink.Coordinates.Descent

/-!
## Countable orbits over complex subfields

A transcendental element can be sent to any element of its
transcendence basis and translated by any element of the base
field. A countable orbit would force both sets to be countable.
-/

namespace ZilberPink

open Set Cardinal
open private extend_on_basis from ZilberPink.ComplexRational

theorem algebraic_of_countable_relative_orbit (K : IntermediateField ℚ ℂ) {x : ℂ}
    (h : {y | ∃ σ : ℂ ≃+* ℂ, (∀ c : ℂ, c ∈ K → σ c = c) ∧ σ x = y}.Countable) :
    IsAlgebraic K x := by
  classical
  by_contra ht
  have hi : AlgebraicIndepOn K id {x} :=
    (algebraicIndependent_singleton_iff (⟨x, rfl⟩ : ({x} : Set ℂ))).mpr ht
  obtain ⟨s, hsub, hs⟩ := exists_isTranscendenceBasis_superset hi
  let i : s := ⟨x, hsub rfl⟩
  let O := {y | ∃ σ : ℂ ≃+* ℂ, (∀ c : ℂ, c ∈ K → σ c = c) ∧ σ x = y}
  have hm (j : s) (c : K) : j.val + c.val ∈ O := by
    let f : MvPolynomial s K →ₐ[K] MvPolynomial s K :=
      MvPolynomial.aeval (fun k => MvPolynomial.X (Equiv.swap i j k) + MvPolynomial.C c)
    let g : MvPolynomial s K →ₐ[K] MvPolynomial s K :=
      MvPolynomial.aeval (fun k => MvPolynomial.X (Equiv.swap i j k) - MvPolynomial.C c)
    have hfg : f.comp g = AlgHom.id K _ := by
      ext k : 1
      simp [f, g]
    have hgf : g.comp f = AlgHom.id K _ := by
      ext k : 1
      simp [f, g]
    obtain ⟨σ, hσ⟩ := extend_on_basis hs (AlgEquiv.ofAlgHom f g hfg hgf).toRingEquiv
    refine ⟨σ, fun a ha => ?_, ?_⟩
    · simpa [f] using hσ (MvPolynomial.C (⟨a, ha⟩ : K))
    simpa [f, i] using hσ (MvPolynomial.X i)
  haveI : Countable s := (h.mono (show s ⊆ O from fun y hy => by
    simpa using hm ⟨y, hy⟩ 0)).to_subtype
  haveI : Countable K := ((h.image (fun t => t - x)).mono
    (show (K : Set ℂ) ⊆ (fun t => t - x) '' O from fun c hc =>
      ⟨x + c, hm i ⟨c, hc⟩, add_sub_cancel_left ..⟩)).to_subtype
  have hh := IsAlgClosed.cardinal_le_max_transcendence_basis' (Subtype.val : s → ℂ) hs
  have he : #ℂ ≤ ℵ₀ := hh.trans (max_le (max_le mk_le_aleph0 mk_le_aleph0) le_rfl)
  rw [mk_complex] at he
  exact not_le_of_gt aleph0_lt_continuum he

end ZilberPink

/-!
## Complex parameters for the image of a regular map

The projection of the graph admits a constructible test. Fix the
coefficients of its equations and inequations and those defining the
ambient principal open. The image itself is then stable, even if the
map has infinite fibers. No action on the source is specified.
-/

namespace ZilberPink.Coordinates.Descent
open AffinePrincipal Set
noncomputable section

private theorem eval_conjugate {d : ℕ} (q : PrimeChart.Pol d) (σ : ℂ ≃+* ℂ)
    (h : ∀ c ∈ q.support.image q.coeff, σ c = c) (z : Vec d) :
    MvPolynomial.eval (σ ∘ z) q = σ (MvPolynomial.eval z q) := by
  have hq : MvPolynomial.map σ.toRingHom q = q := by
    ext m
    rw [MvPolynomial.coeff_map]
    by_cases hm : m ∈ q.support
    · exact h _ (Finset.mem_image_of_mem _ hm)
    rw [MvPolynomial.notMem_support_iff.mp hm, map_zero]
  have he := MvPolynomial.map_eval σ.toRingHom z q
  rw [hq] at he
  exact he.symm

/-- A finite set of complex parameters suffices for the entire image,
independently of the dimension or arithmeticity of the source. -/
theorem finite_parameters_image {d : ℕ} {p : PrimeChart.Pol d} {hp : p ≠ 0} {A : ModelObj}
    {f : A.X → (obj p hp).X} (hf : A.M.RegularInCharts (obj p hp).M f) :
    ∃ S : Finset ℂ, ∀ σ : ℂ ≃+* ℂ, (∀ c ∈ S, σ c = c) →
      ∀ x, ∃ y, σ ∘ coord (f x) = coord (f y) := by
  classical
  obtain ⟨H, hH, hr⟩ := A.M.test_snd_image (model p) hf.isClosedEmbedding_graph.isClosed_range
  obtain ⟨F, hF⟩ := hH.basic
  let Q := F.biUnion (fun C => insert C.f (Finset.univ.image C.g))
  refine ⟨p.support.image p.coeff ∪ Q.biUnion (fun q => q.support.image q.coeff), ?_⟩
  intro σ hσ x
  have hp' : MvPolynomial.eval (σ ∘ coord (f x)) p ≠ 0 := by
    rw [eval_conjugate p σ (fun c hc => hσ c (Finset.mem_union_left _ hc))]
    exact (map_ne_zero σ).mpr (back p (f x)).property
  let y := into p ⟨σ ∘ coord (f x), hp'⟩
  have hy : coord y = σ ∘ coord (f x) := by simp [coord, y]
  have he : (model p).chart 0 y = σ ∘ (model p).chart 0 (f x) := by
    funext j
    refine Fin.cases ?_ (fun i => congrFun hy i) j
    simp only [Function.comp_apply, ProjectiveModel.chart, div_self (nonzero p _), map_one]
  have hx := (hr (f x) 0 (nonzero p _)).mpr ⟨_, ⟨x, rfl⟩, rfl⟩
  obtain ⟨C, hC, hg, hn⟩ := (hF _).mp hx
  have hq (q : PrimeChart.Pol (d+1)) (hq : q ∈ insert C.f (Finset.univ.image C.g)) :
      MvPolynomial.eval ((model p).chart 0 y) q = σ (MvPolynomial.eval ((model p).chart 0 (f x)) q) := by
    rw [he]
    refine eval_conjugate q σ (fun c hc => hσ c (Finset.mem_union_right _ ?_)) _
    exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_biUnion.mpr ⟨C, hC, hq⟩, hc⟩
  have ht : (model p).chart 0 y ∈ H := by
    refine (hF _).mpr ⟨C, hC, fun i => ?_, ?_⟩
    · rw [hq (C.g i) (by simp), hg, map_zero]
    rw [hq C.f (Finset.mem_insert_self ..)]
    exact (map_ne_zero σ).mpr hn
  obtain ⟨_, ⟨u, rfl⟩, hu⟩ := (hr y 0 (nonzero p _)).mp ht
  exact ⟨u, hy.symm.trans (congrArg coord hu.symm)⟩

end
end ZilberPink.Coordinates.Descent

/-!
## Fields of definition of relative optima

On a principal open, rational jet comparisons permute the source-defect
optima inside an invariant closed subset. The orbit of each optimum
is countable, so every scalar fixed by its stabilizer is algebraic
over the original field.
-/

namespace ZilberPink.Coordinates.Descent

open AffinePrincipal Set MvPolynomial
open private countable_of_factors from ZilberPink.ADCCountable
noncomputable section
variable {d r : ℕ} {p : PrimeChart.Pol d} {hp : p ≠ 0} {V : Variation (obj p hp).M r}

namespace RationalJetComparisons

private def preserving (Z : Set (Vec d)) : Subgroup (ℂ ≃+* ℂ) where
  carrier := {σ | ∀ v, σ ∘ v ∈ Z ↔ v ∈ Z}
  one_mem' := fun _ => Iff.rfl
  mul_mem' hs ht := fun v => (hs _).trans (ht v)
  inv_mem' {σ} hs := by
    intro v
    have he : σ ∘ ((σ⁻¹ : ℂ ≃+* ℂ) ∘ v) = v := funext fun _ => σ.apply_symm_apply _
    exact (hs _).symm.trans (by rw [he])

section
variable {K : IntermediateField ℚ ℂ} (h : RationalJetComparisons (hp := hp) V K)
    {A : Set (obj p hp).X} (hA : IsClosed A)
    (ha : ∀ σ : ℂ ≃+* ℂ, (∀ c ∈ K, σ c = c) → ∀ x ∈ A, ∃ y ∈ A, σ ∘ coord x = coord y)
include h hA ha

private theorem algebraic_of_stabilizer {Y : Subvariety (obj p hp).X}
    (hY : Y ∈ optima V.data.e (inside A)) {a : ℂ}
    (hf : ∀ σ ∈ preserving (coord '' (Y : Set (obj p hp).X)), σ a = a) : IsAlgebraic K a := by
  let G := {σ : ℂ ≃+* ℂ // ∀ c ∈ K, σ c = c}
  let inv (σ : G) : G := ⟨σ.val.symm, fun c hc => σ.val.injective
    ((σ.val.apply_symm_apply _).trans (σ.property c hc).symm)⟩
  have H (σ : G) (x : part p) : ∃ y : part p, σ.val ∘ coord x = coord y := by
    obtain ⟨y, _, he, _⟩ := h σ.val σ.property x
    exact ⟨y, he⟩
  let s (σ : G) := pointAction σ.val (H σ) (H (inv σ))
  have he (σ : G) (x : part p) : σ.val ∘ coord x = coord (s σ x) := coord_pointAction ..
  have hs (σ : G) : MapsTo (s σ) A A := by
    intro x hx
    obtain ⟨y, hy, hy'⟩ := ha σ.val σ.property x hx
    rwa [vec_injective p ((he σ x).symm.trans hy')]
  have hi (σ : G) : s σ '' A = A := by
    refine Subset.antisymm (hs σ).image_subset fun x hx => ?_
    exact ⟨s (inv σ) x, hs (inv σ) hx, (s σ).apply_symm_apply _⟩
  let g (σ : G) := subvarietyAction (s σ) Y
  have hc : (range g).Countable := by
    apply (V.countable_optima_smooth (obj p hp).smooth (V.closedTransported (obj p hp).smooth) hA).mono
    rintro _ ⟨σ, rfl⟩
    have hj := h.optima_action σ.property (H σ) (H (inv σ)) A
    exact (hj.trans (congrArg (fun B => optima V.data.e (inside B)) (hi σ))).subset ⟨Y, hY, rfl⟩
  have hh (σ : G) (v : Vec d) : σ.val ∘ v ∈ coord '' (g σ : Set (part p)) ↔
      v ∈ coord '' (Y : Set (obj p hp).X) := by
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩,hv⟩
      exact ⟨x, hx, funext fun i => σ.val.injective (congrFun ((he σ x).trans hv) i)⟩
    rintro ⟨x, hx, rfl⟩
    exact ⟨s σ x, ⟨x, hx, rfl⟩,(he σ x).symm⟩
  have hl : (range (fun σ : G => σ.val a)).Countable := by
    apply countable_of_factors _ g hc
    intro σ τ heq
    have hb : τ.val.symm * σ.val ∈ preserving (coord '' (Y : Set (obj p hp).X)) := by
      intro v
      have hv : τ.val ∘ ((τ.val.symm * σ.val) ∘ v) = σ.val ∘ v :=
        funext fun _ => τ.val.apply_symm_apply _
      rw [← hh τ, hv, ← heq, hh]
    exact τ.val.symm.injective ((hf _ hb).trans (τ.val.symm_apply_apply a).symm)
  exact algebraic_of_countable_relative_orbit K (hl.mono (by
    rintro y ⟨σ,hs, rfl⟩
    exact ⟨⟨σ,hs⟩,rfl⟩))

theorem optimal_point_algebraic {x : (obj p hp).X}
    (hx : ZilberPink.point x ∈ optima V.data.e (inside A)) (i : Fin d) : IsAlgebraic K (coord x i) := by
  apply algebraic_of_stabilizer h hA ha hx
  intro σ hs
  obtain ⟨_, rfl, he⟩ := (hs (coord x)).mpr ⟨x, rfl, rfl⟩
  exact (congrFun he i).symm

/-- The equations cut out the optimum relative to the given principal open. -/
theorem optimal_equations {Y : Subvariety (obj p hp).X} (hY : Y ∈ optima V.data.e (inside A)) :
    ∃ F : Finset (PrimeChart.Pol d), (∀ q ∈ F, ∀ m, IsAlgebraic K (coeff m q)) ∧
      ∀ x, x ∈ (Y : Set (obj p hp).X) ↔ ∀ q ∈ F, eval (coord x) q = 0 := by
  let Z := coord '' (Y : Set (obj p hp).X)
  let B := preserving Z
  let E := {q : PrimeChart.Pol d | RiemannCover.FixedPoly B q ∧ ∀ y ∈ Z, eval y q = 0}
  have hf : (Ideal.span E).FG := IsNoetherian.noetherian _
  obtain ⟨F, hFE, hF⟩ := (Submodule.fg_span_iff_fg_span_finset_subset E).mp hf
  refine ⟨F, ?_, fun x => ⟨fun hx q hq => (hFE hq).2 _ ⟨x, hx, rfl⟩,fun hx => ?_⟩⟩
  · intro q hq m
    apply algebraic_of_stabilizer h hA ha hY
    intro σ hs
    have he := congrArg (coeff m) ((hFE hq).1 σ hs)
    rwa [coeff_map] at he
  have hv : E ⊆ RingHom.ker (eval (coord x)) := by
    rw [← Submodule.span_le, hF, Submodule.span_le]
    exact hx
  obtain ⟨D, hD⟩ := Incidence.finite_equations (hp := hp) Y.isClosed
  refine (hD x).mpr fun q hq => ?_
  by_contra hn
  have hh : ∀ y ∈ Z, eval y q = 0 := by
    rintro _ ⟨u, hu, rfl⟩
    exact (hD u).mp hu q hq
  obtain ⟨f, hf, hz, hne⟩ := RiemannCover.fixed_separator B (fun _ hs v => (hs v).mpr) hh hn
  exact hne (hv ⟨hf, hz⟩)

end

/-- One set of parameters works for every optimum of the closed input.
The equations of each optimum are defined over a finite extension of
the enlarged field. The extension may depend on the optimum. -/
theorem complex_optima {K₀ : IntermediateField ℚ ℂ} (h : RationalJetComparisons (hp := hp) V K₀)
    (A : Set (obj p hp).X) (hA : IsClosed A) :
    ∃ S : Finset ℂ, ∀ (K : IntermediateField ℚ ℂ), K₀ ≤ K → (∀ c ∈ S, c ∈ K) →
      ∀ Y ∈ optima V.data.e (inside A),
        ∃ F : Finset (PrimeChart.Pol d), (∀ q ∈ F, ∀ m, IsAlgebraic K (coeff m q)) ∧
          ∀ x, x ∈ (Y : Set (obj p hp).X) ↔ ∀ q ∈ F, eval (coord x) q = 0 := by
  classical
  obtain ⟨D, hD⟩ := Incidence.finite_equations (hp := hp) hA
  refine ⟨D.biUnion (fun q => q.support.image q.coeff), fun K hK hc Y hY => ?_⟩
  have ht : RationalJetComparisons (hp := hp) V K := fun σ hσ => h σ (fun c h' => hσ c (hK h'))
  refine ht.optimal_equations hA ?_ hY
  intro σ hσ x hx
  obtain ⟨y, _, hy, _⟩ := ht σ hσ x
  refine ⟨y, (hD y).mpr (fun q hq => ?_), hy⟩
  have hx' : eval (coord x) q = 0 := (hD x).mp hx q hq
  change eval (coord y) q = 0
  rw [←hy, eval_conjugate q σ (fun c hv => hσ c (hc c (Finset.mem_biUnion.mpr ⟨q, hq, hv⟩))),
    hx', map_zero]

end RationalJetComparisons

namespace ZariskiPresentation.RationalTransport

variable {J : PlaneVariation.Operation r} {T : ZariskiPresentation (hp := hp) V J}

theorem number_field_comparisons (h : T.RationalTransport) (ha : PrimeChart.ArithmeticProjection.Algebraic p) :
    ∃ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K ∧ RationalJetComparisons (hp := hp) V K := by
  obtain ⟨K, hK, hF, _⟩ := h.number_field ha
  refine ⟨K, hK, fun σ hc x => ?_⟩
  obtain ⟨hs, hy⟩ := hF σ hc
  obtain ⟨y, he⟩ := hy x
  exact ⟨y, _, he, T.transport_det hs he, T.transport_jets hs he, h σ hs x y he⟩

/-- On an arithmetic principal open the field for the system can
be a number field. The input may still require complex parameters. -/
theorem complex_optima (h : T.RationalTransport) (ha : PrimeChart.ArithmeticProjection.Algebraic p) :
    ∃ K₀ : IntermediateField ℚ ℂ, FiniteDimensional ℚ K₀ ∧
      ∀ (A : Set (obj p hp).X), IsClosed A → ∃ S : Finset ℂ,
        ∀ (K : IntermediateField ℚ ℂ), K₀ ≤ K → (∀ c ∈ S, c ∈ K) →
          ∀ Y ∈ optima V.data.e (inside A),
            ∃ F : Finset (PrimeChart.Pol d), (∀ q ∈ F, ∀ m, IsAlgebraic K (coeff m q)) ∧
              ∀ x, x ∈ (Y : Set (obj p hp).X) ↔ ∀ q ∈ F, eval (coord x) q = 0 := by
  obtain ⟨K₀, hK₀, h₀⟩ := h.number_field_comparisons ha
  exact ⟨K₀, hK₀, h₀.complex_optima⟩

end ZariskiPresentation.RationalTransport
end
end ZilberPink.Coordinates.Descent

namespace ZilberPink.Coordinates.Descent
open AffinePrincipal Set
noncomputable section

variable {d r : ℕ} {p : PrimeChart.Pol d} {hp : p ≠ 0} {V : Variation (obj p hp).M r}
    {K₀ : IntermediateField ℚ ℂ}

/-- A regular map into the base adds finitely many complex parameters.
The witnesses on its pullback do not require an action on the source. -/
theorem RationalJetComparisons.complex_inputs (h : RationalJetComparisons (hp := hp) V K₀)
    {A : ModelObj} {f : A.X → (obj p hp).X} (hf : A.M.RegularInCharts (obj p hp).M f) :
    ∃ S : Finset ℂ, ∀ (K : IntermediateField ℚ ℂ), K₀ ≤ K → (∀ c ∈ S, c ∈ K) →
      (V.pullback hf).RationalLossWitnesses (C := A) K (fun x => coord (f x)) := by
  obtain ⟨S,hS⟩ := finite_parameters_image (A := A) hf
  refine ⟨S,fun K hK hc x _ σ hσ => ?_⟩
  obtain ⟨y,he⟩ := hS σ (fun c h' => hσ c (hc c h')) x
  obtain ⟨E,ht,hm,hr⟩ := h.comparison (fun c h' => hσ c (hK h')) he
  exact ⟨y,E,he,ht,hm.flags,hr⟩

end
end ZilberPink.Coordinates.Descent
