import Mathlib.RingTheory.Ideal.GoingUp
import ZilberPink.AndreModularBranch
import ZilberPink.BBTSquareNodeArithmetic
import ZilberPink.DisjointCuspSystems
import ZilberPink.HeckeSlicesProjection
import ZilberPink.ModularValuationOptima
import ZilberPink.PeriodRationalImageOpen

/-!
# Finiteness on polynomial curves of modular invariants

Outside a finite set of parameter values, suppose at least `k-1`
non-CM period classes survive. Every optimum other than an input
component is contained in the finite set above the exceptional values.
-/

namespace ZilberPink.Legendre.ModularValuation

open Set Coordinates Factors TriangleCusp ModelObj
noncomputable section

variable {k : ℕ} {f : Fin k → Polynomial ℂ} {T : Set ℂ} {A : Set (power k).X}

def polynomialCurve (f : Fin k → Polynomial ℂ) : Set (power k).X :=
  {x | ∃ t, ∀ i, js (origin.slot line k) x i = (f i).eval t}

theorem finite_optima_polynomialCurve (hT : T.Finite)
    (h : ∀ (t : ℂ) (u : Fin k → ℂ), (∀ i, u i ∉ twice ∧ jInvariant (u i) = (f i).eval t) →
      (parameterClasses u).ncard + 2 ≤ k → t ∈ T)
    (hA : IsClosed A) (hs : A ⊆ polynomialCurve f) :
    (optima (joint k).V.data.e (inside A)).Finite := by
  let D := ⋃ t ∈ T, (invariants k) ⁻¹' {into (fun i => (f i).eval t)}
  have hd : D.Finite := hT.biUnion (fun t _ => finite_invariants k _)
  have hi : (inside D).Finite := hd.powerset.preimage SetLike.coe_injective.injOn
  letI := (power k).M.noetherian
  apply ((finite_maximalMembers_inside hA).union hi).subset
  intro Z hZ
  by_cases hm : ∃ Y ∈ inside A, Z < Y
  swap
  · exact Or.inl ⟨hZ.1,fun Y hY he => hm ⟨Y,hY,he⟩⟩
  obtain ⟨Y,hY,he⟩ := hm
  have hdim := sdim_strictMono (power k).smooth.1 he
  have hgap := hZ.2 Y hY he
  let V := (joint k).V
  change V.data.a Z - sdim Z < V.data.a Y - sdim Y at hgap
  obtain ⟨y,_,hy⟩ := (V.domain_isGreatest Y).1
  have hr : V.data.a Y ≤ k := by
    rw [←hy,show V = (joint k).V from rfl,rank_ordinary]
    have hu := parameterClasses_le (values (origin.slot line k) y)
    rw [Nat.card_fin] at hu
    exact_mod_cast hu
  right
  intro x hx
  obtain ⟨t,ht⟩ := hs (hZ.1 hx)
  have hu : V.pointOrbitRank x ≤ V.data.a Z := (V.domain_isGreatest Z).2 ⟨x,hx,rfl⟩
  have hp := rank_ordinary k x
  change V.pointOrbitRank x = _ at hp
  have ht' := h t (values (origin.slot line k) x)
    (fun i => ⟨AffineLine.coord_notMem (origin.slot line k i x),ht i⟩) (by omega)
  exact mem_iUnion₂.mpr ⟨t,ht',congrArg into (funext ht)⟩

/-- A regular map into a closed part of the lift gives the finite
union conclusion at arithmetic level for all further pullbacks. -/
theorem polynomialCurve_zilberPink (hT : T.Finite)
    (h : ∀ (t : ℂ) (u : Fin k → ℂ), (∀ i, u i ∉ twice ∧ jInvariant (u i) = (f i).eval t) →
      (parameterClasses u).ncard + 2 ≤ k → t ∈ T)
    (hA : IsClosed A) (hs : A ⊆ polynomialCurve f)
    {B : ModelObj} {g : B.X → (power k).X} (hg : B.M.RegularInCharts (power k).M g)
    (hB : ∀ x, g x ∈ A) : Variation.PullbackZilberPink (A:=B) ((joint k).V.pullback hg) := by
  apply (Variation.pullbackZilberPink_iff (A:=B) _).mpr
  refine Variation.finiteOptima_pullback_of_images (A:=power k) (joint k).V hg fun Y => ?_
  exact finite_optima_polynomialCurve hT h (hg.imageClosure Y).isClosed
    ((closure_minimal (image_subset_iff.mpr (fun x _ => hB x)) hA).trans hs)

end
end ZilberPink.Legendre.ModularValuation

/-!
# Closed images of polynomial parametrizations

A nonconstant coordinate makes the parameter integral over the
coordinate ring. Lying over lifts any common zero of the relations
to a proper ideal in the univariate polynomial ring.
-/

namespace ZilberPink.Legendre.ModularValuation

open Set Polynomial Coordinates TriangleCusp
noncomputable section

variable {k : ℕ} (f : Fin k → Polynomial ℂ)

private theorem integral_substitution {i : Fin k} (hi : (f i).natDegree ≠ 0) :
    (MvPolynomial.aeval f : MvPolynomial (Fin k) ℂ →ₐ[ℂ] Polynomial ℂ).toRingHom.IsIntegral := by
  let R := MvPolynomial (Fin k) ℂ
  let F : R →ₐ[ℂ] Polynomial ℂ := MvPolynomial.aeval f
  letI := F.toRingHom.toAlgebra
  have hc (c : ℂ) : IsIntegral R (C c) := by
    have h := isIntegral_algebraMap (R:=R) (A:=Polynomial ℂ) (x:=MvPolynomial.C c)
    change IsIntegral R (F (MvPolynomial.C c)) at h
    simpa [F,R] using h
  have hf : IsIntegral R (f i) := by
    have h := isIntegral_algebraMap (R:=R) (A:=Polynomial ℂ) (x:=MvPolynomial.X i)
    change IsIntegral R (F (MvPolynomial.X i)) at h
    simpa [F,R] using h
  let p := f i * C (f i).leadingCoeff⁻¹
  have hn : f i ≠ 0 := fun h => hi (by simp [h])
  have hm : p.Monic := monic_mul_leadingCoeff_inv hn
  have hd : p.natDegree ≠ 0 := by
    rw [show p = f i * C (f i).leadingCoeff⁻¹ from rfl,
      natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.mpr hn))]
    exact hi
  have hX : IsIntegral R (X : Polynomial ℂ) := by
    apply IsIntegral.of_aeval_monic (hm.map (algebraMap ℂ R)) (by rwa [natDegree_map])
    have he : (algebraMap R (Polynomial ℂ)).comp (algebraMap ℂ R) = algebraMap ℂ (Polynomial ℂ) := F.comp_algebraMap
    rw [aeval_def,eval₂_map,he,←aeval_def,aeval_X_left_apply]
    exact hf.mul (hc _)
  intro q
  change IsIntegral R q
  induction q using Polynomial.induction_on' with
  | add _ _ hp hq => exact hp.add hq
  | monomial n c => rw [←C_mul_X_pow_eq_monomial]; exact (hc c).mul (hX.pow n)

theorem exists_parameter (v : Fin k → ℂ)
    (h : ∀ p : MvPolynomial (Fin k) ℂ, MvPolynomial.aeval f p = 0 → MvPolynomial.eval v p = 0) :
    ∃ t, ∀ i, v i = (f i).eval t := by
  by_cases hc : ∀ i, (f i).natDegree = 0
  · refine ⟨0,fun i => ?_⟩
    have he := eq_C_of_natDegree_eq_zero (hc i)
    have h' := h (MvPolynomial.X i - MvPolynomial.C ((f i).coeff 0)) (by
      rw [map_sub,MvPolynomial.aeval_X,MvPolynomial.aeval_C,Polynomial.algebraMap_eq,←he,sub_self])
    rw [he,eval_C]
    simpa only [map_sub,MvPolynomial.eval_X,MvPolynomial.eval_C,sub_eq_zero] using h'
  push Not at hc
  obtain ⟨i,hi⟩ := hc
  let F : MvPolynomial (Fin k) ℂ →ₐ[ℂ] Polynomial ℂ := MvPolynomial.aeval f
  let I := RingHom.ker (MvPolynomial.eval v)
  let D := I.map F.toRingHom
  have hker : RingHom.ker F.toRingHom ≤ I := fun p hp => h p hp
  have hd : D ≠ ⊤ := fun he => RingHom.ker_ne_top (MvPolynomial.eval v)
    ((Ideal.map_eq_top_iff_of_ker_le F.toRingHom hker (integral_substitution f hi)).mp he)
  let g := Submodule.IsPrincipal.generator D
  have hg : g.degree ≠ 0 := fun he => hd (D.eq_top_of_isUnit_mem
    (Submodule.IsPrincipal.generator_mem D) (isUnit_iff_degree_eq_zero.mpr he))
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_root g hg
  refine ⟨t,fun j => ?_⟩
  have hj : MvPolynomial.X j - MvPolynomial.C (v j) ∈ I := by simp [I]
  have h' : f j - C (v j) ∈ D := by
    simpa [F] using (Ideal.mem_map_of_mem F.toRingHom hj)
  have hv := ht.dvd ((Submodule.IsPrincipal.mem_iff_generator_dvd D).mp h')
  symm
  simpa only [IsRoot,eval_sub,eval_C,sub_eq_zero] using hv

theorem polynomialCurve_closed : IsClosed (polynomialCurve f) := by
  let R := {p : MvPolynomial (Fin k) ℂ | MvPolynomial.aeval f p = 0}
  have he : polynomialCurve f = ⋂ p ∈ R, {x | MvPolynomial.eval (HeckeExcess.Invariants x) p = 0} := by
    ext x
    simp only [mem_iInter,mem_setOf_eq]
    constructor
    · rintro ⟨t,ht⟩ p hp
      have hh : (aeval t).comp (MvPolynomial.aeval f) = MvPolynomial.aeval (HeckeExcess.Invariants x) := by
        ext i
        simpa using (ht i).symm
      change MvPolynomial.aeval (HeckeExcess.Invariants x) p = 0
      rw [←hh,AlgHom.comp_apply,hp,map_zero]
    · exact exists_parameter f (HeckeExcess.Invariants x)
  rw [he]
  exact isClosed_iInter fun p => isClosed_iInter fun _ => HeckeExcess.closed_test p

theorem polynomialCurve_infinite {i : Fin k} (hi : (f i).natDegree ≠ 0) :
    (polynomialCurve f).Infinite := by
  intro h
  apply Set.infinite_univ (α:=ℂ)
  apply (h.image (fun x => HeckeExcess.Invariants x i)).subset
  intro u _
  obtain ⟨t,ht⟩ := IsAlgClosed.eval_surjective hi u
  obtain ⟨x,hx⟩ := HeckeExcess.surjective_invariants k (fun j => (f j).eval t)
  exact ⟨x,⟨t,congrFun hx⟩,(congrFun hx i).trans ht⟩

open ModelObj Factors in
theorem polynomialCurve_positive_component {i : Fin k} (hv : (f i).natDegree ≠ 0) :
    ∃ Y ∈ maximalMembers (inside (polynomialCurve f)), 0 < sdim Y := by
  have hc := polynomialCurve_closed f
  have hi := polynomialCurve_infinite f hv
  letI := (power k).M.noetherian
  letI := (power k).M.t1
  by_contra! hn
  have hf (Y : Subvariety (power k).X) (hY : Y ∈ maximalMembers (inside (polynomialCurve f))) :
      (Y : Set (power k).X).Finite := by
    obtain ⟨x,hx⟩ := Y.isIrreducible.nonempty
    have he : point x = Y := by
      by_contra h
      have ht := sdim_strictMono (power k).smooth.1 (lt_of_le_of_ne (show point x ≤ Y from singleton_subset_iff.mpr hx) h)
      exact (hn Y hY).not_gt ((Int.natCast_nonneg _).trans_lt ht)
    rw [←he]
    exact finite_singleton _
  apply hi
  apply ((finite_maximalMembers_inside hc).biUnion hf).subset
  intro x hx
  obtain ⟨Y,hY,he⟩ := exists_maximal_inside hc (show point x ∈ inside _ from singleton_subset_iff.mpr hx)
  exact mem_iUnion₂.mpr ⟨Y,hY,he rfl⟩

theorem finite_poly_fiber {p : Polynomial ℂ} (hf : 0 < p.natDegree) (y : ℂ) :
    {t | p.eval t = y}.Finite := by
  by_contra h
  have he := eq_of_infinite_eval_eq p (C y) (by simpa [Infinite] using h)
  simp [he] at hf

open ModelObj Factors in
theorem polynomialCurve_dim_le {i : Fin k} (hi : (f i).natDegree ≠ 0)
    {Y : Subvariety (power k).X} (hY : (Y : Set (power k).X) ⊆ polynomialCurve f) : sdim Y ≤ 1 := by
  let g := origin.slot line k i
  have hg (v : line.X) : (ProjectiveModel.fiberIn g Y v).Finite := by
    let c := jInvariant (AffineLine.coord v)
    have hs := finite_poly_fiber (Nat.pos_of_ne_zero hi) c
    apply (hs.biUnion (fun t _ => finite_invariants k (into (fun j => (f j).eval t)))).subset
    rintro x ⟨hx,hv⟩
    obtain ⟨t,ht⟩ := hY hx
    have he : (f i).eval t = c := (ht i).symm.trans (congrArg (jInvariant ∘ AffineLine.coord) hv)
    exact mem_iUnion₂.mpr ⟨t,he,congrArg into (funext ht)⟩
  rw [←(origin.slot_regular line k i).dimension_of_finite_fiberIn Y hg,←AffineLine.sdim_whole twice]
  exact (sdim_strictMono line.smooth.1).monotone (le_whole _)

end
end ZilberPink.Legendre.ModularValuation

/-!
# Optimal points above a collision of all invariants

Every positive-dimensional subvariety of the lift projects densely
onto the closure of the polynomial image. It thus meets the fibers
over all but finitely many parameters, even without polynomial
recovery of the parameter.
-/

namespace ZilberPink.Legendre.ModularValuation

open Set Coordinates Factors TriangleCusp ModelObj AffineLine
noncomputable section

variable {k : ℕ} {f : Fin k → Polynomial ℂ}

def param (f : Fin k → Polynomial ℂ) (t : Space ∅) : (target k).X :=
  into (fun i => (f i).eval (coord t))

theorem regular_param (f : Fin k → Polynomial ℂ) :
    (model ∅).RegularInCharts (target k).M (param f) := by
  let p (i : Fin k) : PrimeChart.Pol 2 := (f i).eval₂ MvPolynomial.C (MvPolynomial.X 1)
  intro x
  refine ⟨univ,0,(0:Fin (k+1)),Fin.cons 1 p,fun _ => 1,isOpen_univ,mem_univ _,fun y _ =>
    ⟨one_ne_zero,AffinePrincipal.nonzero _ _,fun j => ?_⟩⟩
  have he : (target k).M.chart (0:Fin (k+1)) (param f y) =
      Fin.cons 1 (fun i => (f i).eval (coord y)) := AffinePrincipal.chart_into _ _
  rw [he,chart_zero]
  refine Fin.cases (by simp) (fun i => ?_) j
  have hc : (MvPolynomial.eval ![1,coord y]).comp MvPolynomial.C = RingHom.id ℂ := by ext;simp
  simp only [Fin.cons_succ,map_one,div_one,p,Polynomial.hom_eval₂,hc,MvPolynomial.eval_X]
  exact ⟨one_ne_zero,rfl⟩

/-- All but finitely many parameter values admit a lift in each
positive-dimensional subvariety. -/
theorem polynomialCurve_cofinite {Y : Subvariety (power k).X}
    (hY : (Y : Set (power k).X) ⊆ polynomialCurve f) (hp : 0 < sdim Y) :
    sdim Y = 1 ∧ {t : ℂ | ¬ ∃ x ∈ (Y : Set (power k).X),
      ∀ i, js (origin.slot line k) x i = (f i).eval t}.Finite := by
  let g := regular_invariants k
  let h := regular_param f
  let T := h.imageClosure (whole (Space ∅))
  let C := g.imageClosure Y
  have hv : invariants k '' (Y : Set (power k).X) ⊆ param f '' univ := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨t,ht⟩ := hY hx
    exact ⟨of t (by simp),mem_univ _,congrArg into (funext ht).symm⟩
  have hc : C ≤ T := closure_mono hv
  have hd : sdim C = sdim Y :=
    g.dimension_of_finite_fiberIn Y (fun x => (finite_invariants k x).subset inter_subset_right)
  have ht : sdim T ≤ 1 := (h.sdim_imageClosure_le _).trans_eq (sdim_whole ∅)
  have he : C = T := by
    by_contra hn
    have hh := sdim_strictMono (target k).smooth.1 (lt_of_le_of_ne hc hn)
    omega
  rw [he] at hd
  refine ⟨by omega,?_⟩
  obtain ⟨U,hu,⟨x,hx⟩,hU⟩ := g.exists_open_in_image Y
  obtain ⟨t,_,het⟩ := hv (hU hx)
  have hn : ((param f) ⁻¹' U)ᶜ ≠ univ := by
    intro hf
    exact (hf.ge (mem_univ t)) (show param f t ∈ U from het.symm ▸ hx.2)
  have hf := (CofiniteTopology.isClosed_iff.mp (hu.preimage h.continuous).isClosed_compl).resolve_left hn
  apply (hf.image coord).subset
  intro z hz
  let s : Space ∅ := of z (by simp)
  refine ⟨s,fun hh => ?_,rfl⟩
  have hs : param f s ∈ (C : Set (target k).X) := by
    rw [he]
    exact subset_closure ⟨s,mem_univ _,rfl⟩
  obtain ⟨y,hy,hy'⟩ := hU ⟨hs,hh⟩
  have hr := congrArg (fun x => (AffinePrincipal.back 1 x).val) hy'
  simp only [invariants,Function.comp_apply,param,into,AffinePrincipal.back_into] at hr
  exact hz ⟨y,hy,congrFun hr⟩

theorem polynomialCurve_orbit
    (hFree : ∀ (n : ℕ) (u : Fin k → ℂ),
      (∀ i, u i ∉ twice ∧ jInvariant (u i) = (f i).eval (n:ℂ)) → DisjointCusp.Free u)
    {Y : Subvariety (power k).X} (hY : (Y : Set (power k).X) ⊆ polynomialCurve f)
    (hp : 0 < sdim Y) : sdim Y = 1 ∧ (joint k).V.data.a Y = k := by
  obtain ⟨hd,hfin⟩ := polynomialCurve_cofinite hY hp
  have hn : ∃ (n : ℕ) (x : (power k).X), x ∈ Y ∧
      ∀ i, js (origin.slot line k) x i = (f i).eval (n:ℂ) := by
    by_contra h
    apply infinite_range_of_injective (Nat.cast_injective (R:=ℂ))
    apply hfin.subset
    rintro _ ⟨n,rfl⟩ ⟨x,hx,he⟩
    exact h ⟨n,x,hx,he⟩
  obtain ⟨n,x,hx,he⟩ := hn
  have hr := (hFree n (values (origin.slot line k) x)
    (fun i => ⟨coord_notMem (origin.slot line k i x),he i⟩)).rank
  have hh := (joint k).V.domain_isGreatest Y
  have hl : (joint k).V.pointOrbitRank x ≤ (joint k).V.data.a Y := hh.2 ⟨x,hx,rfl⟩
  rw [rank_ordinary,hr,Nat.card_fin] at hl
  obtain ⟨y,_,hy⟩ := hh.1
  refine ⟨hd,le_antisymm ?_ hl⟩
  rw [←hy,rank_ordinary]
  have hu := parameterClasses_le (values (origin.slot line k) y)
  rw [Nat.card_fin] at hu
  exact_mod_cast hu

/-- A total collision leaves at most one non-CM class, so at
least two dimensions are lost in every larger subvariety. -/
theorem polynomialCurve_optimal (hk : 3 ≤ k)
    (hFree : ∀ (n : ℕ) (u : Fin k → ℂ),
      (∀ i, u i ∉ twice ∧ jInvariant (u i) = (f i).eval (n:ℂ)) → DisjointCusp.Free u)
    {x : (power k).X} (hx : x ∈ polynomialCurve f)
    (he : ∀ i j, js (origin.slot line k) x i = js (origin.slot line k) x j) :
    letI := (power k).M.t1
    point x ∈ optima (joint k).V.data.e (inside (polynomialCurve f)) := by
  letI := (power k).M.t1
  let u := values (origin.slot line k) x
  have hr : (parameterClasses u).ncard ≤ 1 := by
    apply (ncard_le_one (toFinite _)).mpr
    rintro _ ⟨i,_,rfl⟩ _ ⟨j,_,rfl⟩
    exact (same_class_iff (periods u) i j).mpr (ShiftPlane.periodMatch_of_eq
      (coord_notMem (origin.slot line k i x)) (coord_notMem (origin.slot line k j x)) (he i j))
  refine ⟨singleton_subset_iff.mpr hx,fun Y hY hlt => ?_⟩
  have hd : 0 ≤ sdim (point x) := Int.natCast_nonneg _
  have hp := hd.trans_lt (sdim_strictMono (power k).smooth.1 hlt)
  obtain ⟨h₁,h₂⟩ := polynomialCurve_orbit hFree hY hp
  change (joint k).V.data.a (point x) - sdim (point x) < (joint k).V.data.a Y - sdim Y
  rw [(joint k).V.domain_point,h₁,h₂,rank_ordinary]
  change ((parameterClasses u).ncard:ℤ) - sdim (point x) < (k:ℤ)-1
  omega

end
end ZilberPink.Legendre.ModularValuation

/-!
# Repeated polynomial coordinates and constant CM values

A repeated invariant contributes no new non-CM period class.
A constant singular modulus contributes none. Count losses only
after dropping these slots, but bound the optimal subvarieties
in the original Legendre power.
-/

namespace ZilberPink.Legendre.ModularValuation

open Set Coordinates Factors TriangleCusp ModelObj
noncomputable section

variable {k m : ℕ} {f : Fin k → Polynomial ℂ}

def lossParameters (f : Fin k → Polynomial ℂ) : Set ℂ :=
  {t | ∃ u : Fin k → ℂ, (∀ i, u i ∉ twice ∧ jInvariant (u i) = (f i).eval t) ∧
    (parameterClasses u).ncard + 2 ≤ k}

def FiniteDistinctLosses (f : Fin k → Polynomial ℂ) : Prop :=
  ∀ (m : ℕ) (e : Fin m ↪ Fin k), Function.Injective (f ∘ e) →
    (∀ j, f (e j) ∉ Polynomial.C '' Andre.singular) → (lossParameters (f ∘ e)).Finite

private theorem representatives (f : Fin k → Polynomial ℂ) :
    ∃ (m : ℕ) (e : Fin m ↪ Fin k), Function.Injective (f ∘ e) ∧
      range (f ∘ e) = range f \ (Polynomial.C '' Andre.singular) := by
  classical
  let F := range f \ (Polynomial.C '' Andre.singular)
  have : Finite F := ((finite_range f).subset (show F ⊆ range f from fun _ h => h.1)).to_subtype
  letI := Fintype.ofFinite F
  let a := (Fintype.equivFin F).symm
  choose e he using fun j => (a j).property.1
  have hi : Function.Injective (f ∘ e) := by
    intro i j h
    exact a.injective (Subtype.ext ((he i).symm.trans (h.trans (he j))))
  refine ⟨Fintype.card F,⟨e,hi.of_comp⟩,hi,?_⟩
  change range (f ∘ e) = F
  rw [show f ∘ e = Subtype.val ∘ a from funext he,range_comp,a.surjective.range_eq,image_univ,Subtype.range_coe]

private theorem rank_bound {e : Fin m ↪ Fin k}
    (he : range (f ∘ e) = range f \ (Polynomial.C '' Andre.singular))
    {x : (power k).X} (hx : x ∈ polynomialCurve f) :
    (joint k).V.pointOrbitRank x ≤ m := by
  obtain ⟨t,ht⟩ := hx
  let u := values (origin.slot line k) x
  have hu (i) : u i ∉ twice := AffineLine.coord_notMem _
  let c (j : Fin m) := {l | PeriodMatch (u (e j)) (u l)}
  have hh : parameterClasses u ⊆ range c := by
    rintro _ ⟨i,hi,rfl⟩
    have h : f i ∈ range (f ∘ e) := by
      rw [he]
      refine ⟨mem_range_self i,?_⟩
      rintro ⟨y,⟨z,⟨hz,hq⟩,hy⟩,he'⟩
      have hv : jInvariant (u i) = y := (ht i).trans (by rw [←he',Polynomial.eval_C])
      have hr : u i ≠ 0 ∧ u i ≠ 1 := by simpa [twice] using hu i
      exact hi ((exceptional_iff_singular_modulus hr.1 hr.2).mpr ⟨z,hz,hq,hv.trans hy.symm⟩)
    obtain ⟨j,hj⟩ := h
    have hv : jInvariant (u (e j)) = jInvariant (u i) :=
      (ht _).trans ((congrArg (Polynomial.eval t) hj).trans (ht _).symm)
    exact ⟨j,(same_class_iff (periods u) _ _).mpr (ShiftPlane.periodMatch_of_eq (hu _) (hu _) hv)⟩
  rw [rank_ordinary]
  have hr := ncard_le_ncard hh
  rw [←image_univ] at hr
  have hb := hr.trans (ncard_image_le (toFinite univ))
  rw [ncard_univ,Nat.card_fin] at hb
  exact_mod_cast hb

theorem FiniteDistinctLosses.finite_optima (h : FiniteDistinctLosses f)
    {A : Set (power k).X} (hA : IsClosed A) (hs : A ⊆ polynomialCurve f) :
    (optima (joint k).V.data.e (inside A)).Finite := by
  obtain ⟨m,e,hi,he⟩ := representatives f
  let T := lossParameters (f ∘ e)
  have hT : T.Finite := h m e hi (fun j => (he ▸ mem_range_self (f:=f ∘ e) j).2)
  let D := ⋃ t ∈ T, (invariants k) ⁻¹' {into (fun i => (f i).eval t)}
  have hd : D.Finite := hT.biUnion (fun t _ => finite_invariants k _)
  letI := (power k).M.noetherian
  apply ((finite_maximalMembers_inside hA).union (show (inside D).Finite from
    hd.powerset.preimage SetLike.coe_injective.injOn)).subset
  intro Z hZ
  by_cases hy : ∃ Y ∈ inside A, Z < Y
  swap
  · exact Or.inl ⟨hZ.1,fun Y hY hh => hy ⟨Y,hY,hh⟩⟩
  obtain ⟨Y,hY,hlt⟩ := hy
  have hdim := sdim_strictMono (power k).smooth.1 hlt
  have hgap := hZ.2 Y hY hlt
  let V := (joint k).V
  change V.data.a Z - sdim Z < V.data.a Y - sdim Y at hgap
  obtain ⟨y,hy,hv⟩ := (V.domain_isGreatest Y).1
  have hr : V.data.a Y ≤ m := hv ▸ rank_bound he (hs (hY hy))
  right
  intro x hx
  obtain ⟨t,ht⟩ := hs (hZ.1 hx)
  let u := values (origin.slot line k) x
  have hu : V.pointOrbitRank x ≤ V.data.a Z := (V.domain_isGreatest Z).2 ⟨x,hx,rfl⟩
  have hp : V.pointOrbitRank x = (parameterClasses u).ncard := rank_ordinary k x
  obtain ⟨r,_,hh,_⟩ := exists_relative_representatives u e
  have ht' : t ∈ T := ⟨u ∘ e,fun i => ⟨AffineLine.coord_notMem _,ht (e i)⟩,by omega⟩
  exact mem_iUnion₂.mpr ⟨t,ht',congrArg into (funext ht)⟩

theorem FiniteDistinctLosses.zilberPink (h : FiniteDistinctLosses f)
    {B : ModelObj} {g : B.X → (power k).X} (hg : B.M.RegularInCharts (power k).M g)
    (hB : ∀ x, g x ∈ polynomialCurve f) :
    Variation.PullbackZilberPink (A:=B) ((joint k).V.pullback hg) := by
  apply (Variation.pullbackZilberPink_iff (A:=B) _).mpr
  refine Variation.finiteOptima_pullback_of_images (A:=power k) (joint k).V hg fun Y => ?_
  exact h.finite_optima (hg.imageClosure Y).isClosed
    (closure_minimal (image_subset_iff.mpr (fun x _ => hB x)) (polynomialCurve_closed f))

end
end ZilberPink.Legendre.ModularValuation

/-!
# Polynomial invariants on arbitrary bases

No regular choice of the polynomial parameter or global Legendre
lift is needed. Compare point ranks along the finite correspondence
of all Legendre lifts.
-/

namespace ZilberPink.Legendre.ModularValuation

open Set Coordinates Factors TriangleCusp ModelObj AffineLine
noncomputable section

variable {k r : ℕ} {S : ModelObj} {V : Variation S.M r}

def polynomialImage (f : Fin k → Polynomial ℂ) : Subvariety (target k).X :=
  (regular_param f).imageClosure (whole (Space ∅))

theorem mem_polynomialImage (f : Fin k → Polynomial ℂ) (v : Fin k → ℂ) :
    into v ∈ (polynomialImage f : Set (target k).X) ↔ ∃ t, ∀ i, v i = (f i).eval t := by
  constructor
  · intro hv
    apply exists_parameter f v
    intro p hp
    have hh : (polynomialImage f : Set (target k).X) ⊆
        {x | MvPolynomial.eval (AffinePrincipal.back 1 x).val p = 0} := by
      refine closure_minimal ?_ (AffinePrincipal.closed_zero (1 : PrimeChart.Pol k) one_ne_zero p)
      rintro _ ⟨t,_,rfl⟩
      simp only [mem_setOf_eq,param,into,AffinePrincipal.back_into]
      have he : (Polynomial.aeval (coord t)).comp (MvPolynomial.aeval f) =
          MvPolynomial.aeval (fun i => (f i).eval (coord t)) := by ext i; simp
      change MvPolynomial.aeval (fun i => (f i).eval (coord t)) p = 0
      rw [←he,AlgHom.comp_apply,hp,map_zero]
    simpa only [mem_setOf_eq,into,AffinePrincipal.back_into] using hh hv
  rintro ⟨t,ht⟩
  exact subset_closure ⟨of t (by simp),mem_univ _,congrArg into (funext ht).symm⟩

variable {f : Fin k → Polynomial ℂ}

theorem FiniteDistinctLosses.modular (h : FiniteDistinctLosses f) (U : Fin k → UpperCharts S.M)
    (hr : ∀ x, V.pointOrbitRank x = (classes (fun i => (U i).value x x)).ncard)
    (hc : ∀ x, ∃ t : ℂ, ∀ i, (U i).jValue x = (f i).eval t) :
    Variation.PullbackZilberPink (A:=S) V := by
  apply V.pullbackZilberPink_iff.mpr
  intro A hA
  refine DisjointCusp.finite_modular_input (C:=polynomialImage f) U hr hA
    (fun x _ => (mem_polynomialImage f _).mpr (hc x))
    (fun x _ => (V.domain_isGreatest (whole S.X)).2 ⟨x,mem_univ _,rfl⟩) ?_
  exact fun Y hY _ => h.finite_optima Y.isClosed fun x hx => (mem_polynomialImage f _).mp (hY hx)

theorem FiniteDistinctLosses.system (h : FiniteDistinctLosses f) (U : Fin k → UpperCharts S.M)
    (hc : ∀ x, ∃ t : ℂ, ∀ i, (U i).jValue x = (f i).eval t) :
    Variation.PullbackZilberPink (A:=S) (system U).V :=
  h.modular U (system_rank U) hc

end
end ZilberPink.Legendre.ModularValuation
