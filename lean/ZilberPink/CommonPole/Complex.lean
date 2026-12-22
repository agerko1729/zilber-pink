import Mathlib.Algebra.Polynomial.Taylor
import ZilberPink.CommonPole.Finiteness
import ZilberPink.ProjectiveDensity

/-!
# Algebraic values along a polynomial lift

The polynomial coefficients and the parameters may be transcendental.
A subvariety defined over the algebraic numbers has a Zariski
dense set of arithmetic points. All their invariants are algebraic.
-/

namespace ZilberPink.Legendre.ModularValuation

open Set Coordinates Factors TriangleCusp ModelObj AffineLine
noncomputable section

variable {m : ℕ} {f : Fin m → Polynomial ℂ} {Y : Subvariety (power m).X}

private theorem algebraic_js {x : (power m).X} (hx : (power m).M.AlgebraicPoint x) (i : Fin m) :
    IsAlgebraic ℚ (js (origin.slot line m) x i) := by
  let v := js (origin.slot line m) x
  apply algebraic_of_countable_orbit
  apply (countable_singleton (v i)).mono
  rintro _ ⟨σ,rfl⟩
  have h := invariants_equivariant m σ x
  rw [(origin.power_stable line origin_stable stable_line m).act_of_algebraicPoint σ hx] at h
  change into v = (stable_target m).act σ (into v) at h
  rw [←into_equivariant] at h
  have he := congrArg (fun y => (AffinePrincipal.back 1 y).val i) h.symm
  simpa only [into,AffinePrincipal.back_into,Function.comp_apply,mem_singleton_iff] using he

variable (hY : Chow.DefinedOverAlgebraics (power m).M.chow (Y : Set (power m).X))
  (hs : (Y : Set (power m).X) ⊆ polynomialCurve f)
include hY hs

theorem exists_algebraic_values : ∃ t : ℂ, ∀ i, IsAlgebraic ℚ ((f i).eval t) := by
  have hc := (origin.power_stable line origin_stable stable_line m).closure_algebraicPoints hY
  have hn := Y.isIrreducible.nonempty
  rw [←hc,closure_nonempty_iff] at hn
  obtain ⟨x,hx,h⟩ := hn
  obtain ⟨t,ht⟩ := hs hx
  exact ⟨t,fun i => (ht i) ▸ algebraic_js h i⟩

theorem infinite_algebraic_values (hd : 0 < sdim Y) :
    {t : ℂ | ∀ i, IsAlgebraic ℚ ((f i).eval t)}.Infinite := by
  letI := (power m).M.t1
  intro hf
  have h := hf.biUnion fun t _ => finite_invariants m (into (fun i => (f i).eval t))
  have ha : {x ∈ (Y : Set (power m).X) | (power m).M.AlgebraicPoint x}.Finite := by
    apply h.subset
    rintro x ⟨hx,h₀⟩
    obtain ⟨t,ht⟩ := hs hx
    exact mem_iUnion₂.mpr ⟨t,fun i => (ht i) ▸ algebraic_js h₀ i,congrArg into (funext ht)⟩
  have he := (origin.power_stable line origin_stable stable_line m).closure_algebraicPoints hY
  rw [ha.isClosed.closure_eq] at he
  have hy : (Y : Set (power m).X).Subsingleton := by
    by_contra hn
    exact Y.isIrreducible.isConnected.isPreconnected.infinite_of_nontrivial
      (not_subsingleton_iff.mp hn) (he ▸ ha)
  obtain ⟨x,hx⟩ := Y.isIrreducible.nonempty
  have hp : Y = point x := SetLike.coe_injective (hy.eq_singleton_of_mem hx)
  rw [hp,(power m).point_dim] at hd
  exact lt_irrefl _ hd

end
end ZilberPink.Legendre.ModularValuation

/-!
# Adding constant transcendental modular invariants

It suffices to test full-rank curves defined over the algebraic
numbers on three or four slots. An invariant constant along any
such curve is algebraic. No independence of the transcendental
constants from one another is needed.
-/

namespace ZilberPink.Legendre.ModularValuation

open Set Coordinates Factors TriangleCusp DisjointCusp ModelObj
noncomputable section

variable {k m r : ℕ} {f : Fin k → Polynomial ℂ}

def ArithmeticSlices (f : Fin k → Polynomial ℂ) : Prop :=
  ∀ ⦃m : ℕ⦄, m = 3 ∨ m = 4 → ∀ (e : Fin m → Fin k) (Y : Subvariety (power m).X),
    sdim Y ≤ 1 → (joint m).V.data.a Y = m →
    Chow.DefinedOverAlgebraics (power m).M.chow (Y : Set (power m).X) →
    (Y : Set (power m).X) ⊆ polynomialCurve (f ∘ e) →
    (optima (joint m).V.data.e (inside (Y : Set (power m).X))).Finite

theorem polynomialCurve_projection {Y : Subvariety (power k).X}
    (hY : (Y : Set (power k).X) ⊆ polynomialCurve f) (e : Fin m → Fin k) :
    ((projection_regular e).imageClosure Y : Set (power m).X) ⊆ polynomialCurve (f ∘ e) := by
  apply closure_minimal _ (polynomialCurve_closed _)
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨t,ht⟩ := hY hx
  exact ⟨t,fun i => (congrArg jInvariant (congrFun (projection_values e x) i)).trans (ht (e i))⟩

theorem ArithmeticSlices.finite_over (h : ArithmeticSlices f) {Y : Subvariety (power k).X}
    (hY : (Y : Set (power k).X) ⊆ polynomialCurve f) :
    (optima (joint k).V.data.e (inside (Y : Set (power k).X))).Finite := by
  by_cases hd : 0 < sdim Y
  swap
  · exact finite_of_dim_lt_one (joint k).V (by omega)
  have hd' := (polynomialCurve_cofinite hY hd).1.le
  apply finite_curve_of_tests (ordinary_decomposition k) (origin.slot_regular line k) hd'
  · intro e C ha
    by_cases he : Chow.DefinedOverAlgebraics (power 3).M.chow (C : Set (power 3).X)
    · exact h (Or.inl rfl) e C (((projection_regular e).sdim_imageClosure_le Y).trans hd') ha he
        (polynomialCurve_projection hY e)
    exact cube_finite_nonarithmetic C he
  intro e C ha
  have hc : sdim C ≤ 1 := ((projection_regular e).sdim_imageClosure_le Y).trans hd'
  by_cases he : Chow.DefinedOverAlgebraics (power 4).M.chow (C : Set (power 4).X)
  · exact finite_pairs_of_finite hc ha (h (Or.inr rfl) e C hc ha he (polynomialCurve_projection hY e))
  exact finite_pairs_nonarithmetic hc ha he

theorem ArithmeticSlices.finite_optima (h : ArithmeticSlices f)
    {A : Set (power k).X} (hA : IsClosed A) (hs : A ⊆ polynomialCurve f) :
    (optima (joint k).V.data.e (inside A)).Finite := by
  letI := (power k).M.noetherian
  obtain ⟨S,hS,hcl,hir,rfl⟩ := TopologicalSpace.NoetherianSpace.exists_finite_set_isClosed_irreducible hA
  have hu (B : Set (power k).X) (hb : B ∈ S) : (optima (joint k).V.data.e (inside B)).Finite :=
    h.finite_over (Y:=⟨B,hir B hb,hcl B hb⟩) (fun _ hx => hs ⟨B,hb,hx⟩)
  exact (hS.biUnion hu).subset (optima_inside_sUnion_subset _ hS hcl)

variable {B : ModelObj} {V : Variation B.M r}

theorem ArithmeticSlices.zilberPink (h : ArithmeticSlices f)
    {g : B.X → (power k).X} (hg : B.M.RegularInCharts (power k).M g)
    (hB : ∀ x, g x ∈ polynomialCurve f) :
    Variation.PullbackZilberPink (A:=B) ((joint k).V.pullback hg) := by
  apply (Variation.pullbackZilberPink_iff (A:=B) _).mpr
  refine Variation.finiteOptima_pullback_of_images (A:=power k) (joint k).V hg fun Y => ?_
  exact h.finite_over (closure_minimal (image_subset_iff.mpr (fun x _ => hB x)) (polynomialCurve_closed f))

theorem ArithmeticSlices.modular (h : ArithmeticSlices f) (U : Fin k → UpperCharts B.M)
    (hr : ∀ x, V.pointOrbitRank x = (classes (fun i => (U i).value x x)).ncard)
    (hc : ∀ x, ∃ t : ℂ, ∀ i, (U i).jValue x = (f i).eval t) :
    Variation.PullbackZilberPink (A:=B) V := by
  apply V.pullbackZilberPink_iff.mpr
  intro A hA
  refine finite_modular_input (C:=polynomialImage f) U hr hA
    (fun x _ => (mem_polynomialImage f _).mpr (hc x))
    (fun x _ => (V.domain_isGreatest (whole B.X)).2 ⟨x,mem_univ _,rfl⟩) ?_
  exact fun Y hY _ => h.finite_over fun x hx => (mem_polynomialImage f _).mp (hY hx)

theorem ArithmeticSlices.system (h : ArithmeticSlices f) (U : Fin k → UpperCharts B.M)
    (hc : ∀ x, ∃ t : ℂ, ∀ i, (U i).jValue x = (f i).eval t) :
    Variation.PullbackZilberPink (A:=B) (system U).V :=
  h.modular U (system_rank U) hc

theorem algebraic_of_constant_invariant {Y : Subvariety (power k).X}
    (hY : Chow.DefinedOverAlgebraics (power k).M.chow (Y : Set (power k).X))
    {i : Fin k} {c : ℂ} (hc : ∀ x ∈ (Y : Set (power k).X), js (origin.slot line k) x i = c) :
    IsAlgebraic ℚ c := by
  apply algebraic_of_countable_orbit
  apply (countable_singleton c).mono
  rintro _ ⟨σ,rfl⟩
  obtain ⟨x,hx⟩ := Y.isIrreducible.nonempty
  have hy : (DisjointCusp.stable k).act σ x ∈ (Y : Set (power k).X) := by
    rw [← (DisjointCusp.stable k).image_eq_of_definedOverAlgebraics hY σ]
    exact mem_image_of_mem _ hx
  have he := (ordinary_parameters k).equivariant i σ x
  have hv : js (origin.slot line k) ((DisjointCusp.stable k).act σ x) i = σ (js (origin.slot line k) x i) :=
    (congrArg jInvariant he).trans (map_jInvariant σ.toRingEquiv _).symm
  rw [hc x hx,hc _ hy] at hv
  exact hv.symm

/-- Test losses only on selections without constant transcendental values. -/
def MovingLosses (f : Fin k → Polynomial ℂ) : Prop :=
  ∀ ⦃m : ℕ⦄ (e : Fin m → Fin k), (∀ j, f (e j) ∉ Polynomial.C '' {t : ℂ | Transcendental ℚ t}) →
    FiniteDistinctLosses (f ∘ e)

theorem MovingLosses.slices (h : MovingLosses f) : ArithmeticSlices f := by
  intro m _ e Y _ _ ha hY
  refine (h e ?_).finite_optima Y.isClosed hY
  rintro i ⟨c,hc,he⟩
  apply hc
  apply algebraic_of_constant_invariant ha (i:=i)
  intro x hx
  obtain ⟨t,ht⟩ := hY hx
  simpa only [Function.comp_apply,←he,Polynomial.eval_C] using ht i

end
end ZilberPink.Legendre.ModularValuation

/-!
# Complex translations

If a rational polynomial of positive degree has algebraic value, its
argument is algebraic. Thus in any subtuple taking simultaneous
algebraic values, the shifts of the varying coordinates differ by algebraic
numbers. When those differences are rational, one common translation
returns all the varying polynomials to the weighted rational family.
-/

namespace ZilberPink.IncidenceCount

open Legendre ModularValuation Polynomial Set
noncomputable section

variable {k d : ℕ} {l : ℚ}

/-- Algebraic differences of translations are required to be rational. -/
def rationalDifferences (b : Fin k → ℂ) : Prop :=
  ∀ i j, IsAlgebraic ℚ (b i-b j) → ∃ r : ℚ, (r:ℂ) = b i-b j

def translatedCoordinates (d : ℕ) (l : ℚ) (b : ℂ) : Set (Polynomial ℂ) :=
  (fun p => taylor b p) '' weightedCoordinates d l ∪ C '' (Andre.singular ∪ {z | Transcendental ℚ z})

private theorem argument_algebraic (hd : 0 < d) (hl : l ≠ 0) {f : Polynomial ℂ} {s : ℂ}
    (hf : f ∈ weightedCoordinates d l) (hs : IsAlgebraic ℚ (f.eval s)) : IsAlgebraic ℚ s := by
  obtain ⟨m,hm,q,hq,hc,rfl⟩ := hf
  rw [eval_map,←aeval_def] at hs
  apply hs.of_aeval q (by rw [hq];exact (Nat.mul_pos hd hm).ne')
  rw [mem_nonZeroDivisors_iff_ne_zero,hc]
  exact pow_ne_zero _ hl

private theorem weighted_taylor {p : Polynomial ℂ} (h : p ∈ weightedCoordinates d l) (r : ℚ) :
    taylor (r:ℂ) p ∈ weightedCoordinates d l := by
  obtain ⟨m,hm,q,hq,hc,rfl⟩ := h
  refine ⟨m,hm,taylor r q,by rw [natDegree_taylor,hq],by rw [leadingCoeff_taylor,hc],?_⟩
  rw [map_taylor]
  rfl

private theorem common_translation {b : Fin k → ℂ} (hb : rationalDifferences b) (t : ℂ) :
    ∃ c : ℂ, ∀ i, IsAlgebraic ℚ (t+b i) → ∃ r : ℚ, b i = c+r := by
  by_cases h : ∃ i, IsAlgebraic ℚ (t+b i)
  · obtain ⟨j,hj⟩ := h
    refine ⟨b j,fun i hi => ?_⟩
    obtain ⟨r,hr⟩ := hb i j (by simpa only [add_sub_add_left_eq_sub] using hi.sub hj)
    exact ⟨r,by rw [hr];ring⟩
  exact ⟨0,fun i hi => (h ⟨i,hi⟩).elim⟩

theorem translated_slice {b : Fin k → ℂ} {f : Fin k → Polynomial ℂ} (hd : 0 < d) (hl : l ≠ 0)
    (hb : rationalDifferences b) (hf : ∀ i, f i ∈ translatedCoordinates d l (b i))
    {t : ℂ} (ht : ∀ i, IsAlgebraic ℚ ((f i).eval t)) :
    ∃ g : Fin k → Polynomial ℂ, (∀ i, g i ∈ weightedCoordinates d l ∨ g i ∈ C '' Andre.singular) ∧
      polynomialCurve f ⊆ polynomialCurve g := by
  classical
  obtain ⟨c,hc⟩ := common_translation hb t
  have h (i : Fin k) : ∃ g, (g ∈ weightedCoordinates d l ∨ g ∈ C '' Andre.singular) ∧
      ∀ v : ℂ, (f i).eval v = g.eval (v+c) := by
    rcases hf i with ⟨p,hp,he⟩ | ⟨x,hx,he⟩
    · change taylor (b i) p = f i at he
      have h' := ht i
      rw [←he,taylor_eval] at h'
      obtain ⟨r,hr⟩ := hc i (argument_algebraic hd hl hp h')
      exact ⟨_,.inl (weighted_taylor hp r),fun v => by rw [←he,taylor_eval,taylor_eval,hr,add_assoc]⟩
    have ha : IsAlgebraic ℚ x := by simpa only [←he,eval_C] using ht i
    exact ⟨C x,.inr ⟨x,hx.resolve_right (fun hn => hn ha),rfl⟩,fun _ => by rw [←he,eval_C,eval_C]⟩
  choose g hg he using h
  refine ⟨g,hg,?_⟩
  rintro x ⟨s,hs⟩
  exact ⟨s+c,fun i => (hs i).trans (he i s)⟩

end
end ZilberPink.IncidenceCount

/-!
# Polynomial invariants with complex parameters and fixed factors

Project to three or four coordinates. Only curves defined over the
algebraic numbers in those projections need the arithmetic estimate.
One simultaneous algebraic value is enough to put the varying
parameters of such a projection in the same rational translate.
-/

namespace ZilberPink.IncidenceCount

open Coordinates Legendre ModularValuation Factors Set Polynomial
noncomputable section

variable {k d : ℕ} {l : ℚ} {b : Fin k → ℂ} {f : Fin k → Polynomial ℂ}
  (hd : 0 < d) (hl : l ≠ 0) (hb : rationalDifferences b)
  (hf : ∀ i, f i ∈ translatedCoordinates d l (b i))
include hd hl hb hf

theorem translated_slices : ArithmeticSlices f := by
  intro m _ e Y _ _ hY hs
  obtain ⟨t,ht⟩ := exists_algebraic_values hY hs
  obtain ⟨g,hg,h⟩ := translated_slice (b:=b ∘ e) (f:=f ∘ e) hd hl
    (fun i j => hb (e i) (e j)) (fun i => hf (e i)) ht
  exact weighted_finite_optima hd hl hg Y.isClosed (hs.trans h)

/-- Repetitions and arbitrarily many fixed singular moduli and
transcendental values are allowed. The parameter may be chosen
separately at each point. -/
theorem translated_system {B : ModelObj} (U : Fin k → UpperCharts B.M)
    (hc : ∀ x, ∃ t : ℂ, ∀ i, (U i).jValue x = (f i).eval t) :
    Variation.PullbackZilberPink (A:=B) (system U).V :=
  (translated_slices hd hl hb hf).system U hc

omit hb hf

/-- Without a translation, the varying entries have rational
coefficients. The constant transcendental entries are unrestricted. -/
theorem weighted_slices (hf : ∀ i, f i ∈ weightedCoordinates d l ∨
    f i ∈ C '' (Andre.singular ∪ {z | Transcendental ℚ z})) : ArithmeticSlices f := by
  apply translated_slices (b:=fun _ => 0) hd hl (fun _ _ _ => ⟨0,by simp⟩)
  intro i
  exact (hf i).imp_left fun h => ⟨f i,h,by simp⟩

end
end ZilberPink.IncidenceCount
