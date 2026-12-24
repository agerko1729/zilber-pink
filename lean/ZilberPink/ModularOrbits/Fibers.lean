import ZilberPink.AndreOort.Hecke
import ZilberPink.CommonPole.Complex
import ZilberPink.CompactCounts.Embeddings
import ZilberPink.ModularOrbits.Counting
import ZilberPink.PeriodBounds.Forms
import ZilberPink.PointBounds.ScalarHeight
import ZilberPink.UFFiberDimension

/-!
# Heights at isolated points of a regular fiber

Work with arbitrary complex coefficients. At algebraic values, the
height of a regular scalar is controlled linearly by the heights of a
tuple of regular scalars, provided the point is an irreducible component
of its fiber. Compare the graph to a constant graph over the same image
and induct on the closed set where a specialization degenerates.
-/

namespace ZilberPink.ConjugateCount

open Set Coordinates HorizontalDimension Legendre.TriangleCusp MvPolynomial Precision
noncomputable section

variable {B : ModelObj} {m : ℕ} {f : B.X → ℂ} {g : B.X → Vec m}

/-- The singleton is a maximal irreducible closed subset of this fiber. -/
def IsolatedFiber (g : B.X → Vec m) (Y : Subvariety B.X) (x : B.X) : Prop :=
  point x ∈ maximalMembers (inside ((Y : Set B.X) ∩ g ⁻¹' {g x}))

theorem IsolatedFiber.restrict {Y Z : Subvariety B.X} {x : B.X}
    (h : IsolatedFiber g Y x) (hZ : Z ≤ Y) (hx : x ∈ (Z : Set B.X)) : IsolatedFiber g Z x :=
  ⟨singleton_subset_iff.mpr ⟨hx,rfl⟩,fun W hw => h.2 W (hw.trans (inter_subset_inter_left _ hZ))⟩

theorem IsolatedFiber.of_injective {Y : Subvariety B.X} {x : B.X}
    (hi : Function.Injective g) (hx : x ∈ (Y : Set B.X)) : IsolatedFiber g Y x := by
  refine ⟨singleton_subset_iff.mpr ⟨hx,rfl⟩,fun W hw hlt => hlt.not_ge ?_⟩
  exact fun _ hy => hi (hw hy).2

theorem IsolatedFiber.of_curve {Y : Subvariety B.X} {x : B.X}
    (hd : sdim Y ≤ 1) (hn : ¬∃ c, ∀ y ∈ (Y : Set B.X), g y = c)
    (hx : x ∈ (Y : Set B.X)) : IsolatedFiber g Y x := by
  refine ⟨singleton_subset_iff.mpr ⟨hx,rfl⟩,fun W hw hlt => ?_⟩
  have h₁ := sdim_strictMono B.smooth.1 hlt
  rw [B.point_dim] at h₁
  have hne : W ≠ Y := by rintro rfl;exact hn ⟨g x,fun _ hy => (hw hy).2⟩
  have h₂ := sdim_strictMono B.smooth.1 (lt_of_le_of_ne (show W ≤ Y from hw.trans inter_subset_left) hne)
  omega

private theorem affine_separator {D : Set (target m).X} (hd : IsClosed D) {u : Vec m} (hu : into u ∉ D) :
    ∃ p : PrimeChart.Pol m, eval u p ≠ 0 ∧ ∀ v : Vec m, into v ∈ D → eval v p = 0 := by
  let M := (target m).M
  let Y := point (into u)
  let i : Fin (target m).n := (0 : Fin (m+1))
  have hi : ∃ x ∈ (Y : Set _), M.rep x i ≠ 0 := ⟨into u,rfl,AffinePrincipal.nonzero _ _⟩
  obtain ⟨q,hq,he⟩ := M.exists_chart_separator hi hd (fun h => hu (h rfl))
  let Q := MvPolynomial.finSuccEquiv ℂ m q
  have ht (v : Vec m) : eval v (Q.eval 1) = eval (M.chart i (into v)) q := by
    rw [show M.chart i (into v) = Fin.cons 1 v from AffinePrincipal.chart_into _ _]
    change eval v (Q.eval 1) = eval (Fin.cons (1:ℂ) v : Vec (m+1)) (q : PrimeChart.Pol (m+1))
    rw [←(MvPolynomial.finSuccEquiv ℂ m).symm_apply_apply q,PrimeChart.eval_cons]
    change eval v (Q.eval 1) = Q.eval₂ (eval v) 1
    simp
  refine ⟨Q.eval 1,fun hn => hq ((M.mem_chartPrime i Y hi q).mpr ?_),fun v hv =>
    (ht v).trans (he _ hv (AffinePrincipal.nonzero _ _))⟩
  rintro _ rfl _
  exact (ht u).symm.trans hn

private def lift (f : B.X → ℂ) (g : B.X → Vec m) (x : B.X) : (target (m+1)).X :=
  into (Fin.cons (f x) (g x))

private theorem regular_lift (hf : Scalar B f) (hg : ∀ i, Scalar B (fun x => g x i)) :
    B.M.RegularInCharts (target (m+1)).M (lift f g) := by
  apply PeriodAffine.regular_tuple (f := fun x => Fin.cons (f x) (g x))
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact hf
  exact hg j

private theorem separate_lifts (hf : Scalar B f) (hg : ∀ i, Scalar B (fun x => g x i))
    {Y : Subvariety B.X} {x : B.X} (hx : IsolatedFiber g Y x) {c : ℂ} (hc : f x ≠ c) :
    ¬ (Y : Set B.X) ⊆ lift (fun _ => c) g ⁻¹' ((regular_lift hf hg).imageClosure Y : Set _) := by
  let p := regular_lift hf hg
  let q := regular_lift (Scalar.const B c) hg
  let v := lift (fun _ => c) g
  have hxy : x ∈ (Y : Set B.X) := (hx.1 rfl).1
  have hu : point x ∈ maximalMembers (inside (ProjectiveModel.fiberIn v Y (v x))) := by
    refine ⟨singleton_subset_iff.mpr ⟨hxy,rfl⟩,fun W hw => hx.2 W ?_⟩
    intro y hy
    obtain ⟨hy',he⟩ := hw hy
    have ht := congrArg (fun z => Fin.tail (AffinePrincipal.back 1 z).val) (show v y = v x from he)
    refine ⟨hy',?_⟩
    simpa only [mem_preimage,mem_singleton_iff,v,lift,into,AffinePrincipal.back_into,Fin.tail_cons] using ht
  have hq := q.fiber_dim hu
  rw [B.point_dim] at hq
  have hp := p.sdim_imageClosure_le Y
  intro h
  have hle : q.imageClosure Y ≤ p.imageClosure Y :=
    closure_minimal (image_subset_iff.mpr h) (p.imageClosure Y).isClosed
  have hlt : q.imageClosure Y < p.imageClosure Y := by
    refine lt_of_le_of_ne hle (fun e => ?_)
    let P := X (0 : Fin (m+1)) - C c
    have hs : (q.imageClosure Y : Set (target (m+1)).X) ⊆ {w | eval (AffinePrincipal.back 1 w).val P = 0} := by
      apply closure_minimal _ (AffinePrincipal.closed_zero _ _ _)
      rintro _ ⟨y,_,rfl⟩
      simp [lift,into,P]
    rw [e] at hs
    have ht := hs (subset_closure (mem_image_of_mem (lift f g) hxy))
    apply hc
    simpa only [mem_setOf_eq,lift,into,AffinePrincipal.back_into,P,map_sub,eval_X,eval_C,Fin.cons_zero,sub_eq_zero] using ht
  have ht := sdim_strictMono (target (m+1)).smooth.1 hlt
  omega

/-- The degree and height bounds remain separate. -/
theorem isolated_scalar_cost (hf : Scalar B f) (hg : ∀ i, Scalar B (fun x => g x i))
    (Y : Subvariety B.X) :
    ∃ C : ℕ, ∀ {x : B.X}, IsolatedFiber g Y x → IsAlgebraic ℚ (f x) → ∀ {d h : ℕ},
      Locus.ArithmeticCost (g x) d h → Locus.ArithmeticCost (fun _ : Fin 1 => f x) (C*d) (C*(1+h)) := by
  classical
  letI := B.M.noetherian
  letI : WellFoundedLT (Subvariety B.X) :=
    StrictMono.wellFoundedLT (f := fun Z : Subvariety B.X => (⟨Z,Z.isClosed⟩ : TopologicalSpace.Closeds B.X))
      (fun _ _ ht => ht)
  induction Y using (wellFounded_lt (α := Subvariety B.X)).induction with
  | h Y ih =>
    by_cases hn : ∃ x, IsolatedFiber g Y x
    swap
    · exact ⟨0,fun {x} hx => (hn ⟨x,hx⟩).elim⟩
    obtain ⟨x,hx⟩ := hn
    obtain ⟨c,ha,hc⟩ : ∃ c, IsAlgebraic ℚ c ∧ f x ≠ c := by
      by_cases he : f x = 0
      · exact ⟨1,isAlgebraic_one,he.trans_ne zero_ne_one⟩
      exact ⟨0,isAlgebraic_zero,he⟩
    let Z := (regular_lift hf hg).imageClosure Y
    let D := (Y : Set B.X) ∩ lift (fun _ => c) g ⁻¹' (Z : Set _)
    have hD : IsClosed D := Y.isClosed.inter (Z.isClosed.preimage (regular_lift (Scalar.const B c) hg).continuous)
    have hn' : ¬ (Y : Set B.X) ⊆ D := fun ht => separate_lifts hf hg hx hc (ht.trans inter_subset_right)
    let W := maximalMembers (inside D)
    have hW (U : W) : U.val < Y :=
      lt_of_le_of_ne (U.property.1.trans inter_subset_left) (fun e => hn' (e ▸ U.property.1))
    letI := (finite_maximalMembers_inside hD).to_subtype
    choose t ht using fun U : W => ih U.val (hW U)
    obtain ⟨M,hM⟩ := Finite.exists_le t
    let E := {p : PrimeChart.Pol (m+1) | ∀ v : Vec (m+1), into v ∈ (Z : Set _) → eval v p = 0}
    obtain ⟨N,hN⟩ := algebraic_fiber_cost E
    refine ⟨max M N,fun {y} hy ha' {d h} hb => ?_⟩
    have hy' : y ∈ (Y : Set B.X) := (hy.1 rfl).1
    by_cases hd : y ∈ D
    · obtain ⟨U,hU,hu⟩ := exists_maximal_inside hD (show point y ∈ inside D from singleton_subset_iff.mpr hd)
      let u : W := ⟨U,hU⟩
      have hm : t u ≤ max M N := (hM u).trans (le_max_left ..)
      exact (ht u (hy.restrict (hW u).le (hu rfl)) ha' hb).mono (Nat.mul_le_mul_right _ hm) (Nat.mul_le_mul_right _ hm)
    obtain ⟨q,hq,hq'⟩ := affine_separator Z.isClosed
      (show into (Fin.cons c (g y)) ∉ (Z : Set _) from fun h => hd ⟨hy',h⟩)
    have hv : into (Fin.cons (f y) (g y)) ∈ (Z : Set _) := subset_closure ⟨y,hy',rfl⟩
    exact (hN hb ha' (fun _ hp => hp _ hv) ⟨c,ha,q,hq',hq⟩).mono
      (Nat.mul_le_mul_right _ (le_max_right ..)) (Nat.mul_le_mul_right _ (le_max_right ..))

open private degree_height from ZilberPink.PointBounds.ScalarHeight

theorem isolated_scalar_degree (hf : Scalar B f) (hg : ∀ i, Scalar B (fun x => g x i))
    (Y : Subvariety B.X) :
    ∃ C : ℕ, ∀ {x : B.X}, IsolatedFiber g Y x → IsAlgebraic ℚ (f x) →
      ∀ {H : ℝ}, coordinateHeights (g x) H → (minpoly ℚ (f x)).natDegree ≤ C*coordinateDegree (g x) := by
  obtain ⟨M,hM⟩ := isolated_scalar_cost hf hg Y
  refine ⟨M*Module.finrank ℚ Gaussian.field,fun {x} hx ha {H} hv => ?_⟩
  obtain ⟨h,hh⟩ := exists_nat_ge (H/Real.log 2)
  have ht : H ≤ (h:ℝ)*Real.log 2 := (div_le_iff₀ (Real.log_pos (by norm_num))).mp hh
  have hu : coordinateHeights (g x) ((h:ℝ)*Real.log 2) := fun i => ⟨(hv i).1,(hv i).2.mono ht⟩
  rw [mul_assoc]
  exact (degree_height (hM hx ha hu.arithmeticCost)).1

theorem isolated_scalar_height (hf : Scalar B f) (hg : ∀ i, Scalar B (fun x => g x i))
    (Y : Subvariety B.X) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {x : B.X}, IsolatedFiber g Y x → IsAlgebraic ℚ (f x) →
      ∀ {H : ℝ}, 0 ≤ H → coordinateHeights (g x) H → HeightAtMost (minpoly ℚ (f x)) (C*(1+H)) := by
  obtain ⟨M,hM⟩ := isolated_scalar_cost hf hg Y
  refine ⟨2*M,by positivity,fun {x} hx ha {H} hH hv => ?_⟩
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let h := ⌈H/Real.log 2⌉₊
  have hh : H ≤ (h:ℝ)*Real.log 2 := (div_le_iff₀ hl).mp (Nat.le_ceil _)
  have hu : coordinateHeights (g x) ((h:ℝ)*Real.log 2) := fun i => ⟨(hv i).1,(hv i).2.mono hh⟩
  refine (degree_height (hM hx ha hu.arithmeticCost)).2.mono ?_
  have hp : (h:ℝ)*Real.log 2 ≤ H+Real.log 2 := by
    have ht : (h:ℝ) ≤ H/Real.log 2 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    rw [←le_div_iff₀ hl,add_div,div_self hl.ne']
    exact ht
  have hq : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_assoc,mul_comm 2,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

end
end ZilberPink.ConjugateCount

/-!
## Optimal points isolated over arithmetic Hecke orbits

Only a tuple of regular scalars isolating the point in its fiber
needs to have values in the prescribed orbits. The input may have
arbitrary dimension. For a curve a single moving invariant suffices.
-/

namespace ZilberPink.Legendre.HeckeExcess

open Set Coordinates HorizontalDimension ConjugateCount TriangleCusp DisjointCusp ModelObj Factors AffineLine
noncomputable section

variable {k m : ℕ}

private theorem regular_parameter (i : Fin k) : Scalar (power k) (fun x => parameters x i) := by
  have h : Scalar line coord := by
    intro x
    refine ⟨univ,0,0,![1,MvPolynomial.X 1],fun _ => 1,isOpen_univ,mem_univ _,?_⟩
    intro y _
    refine ⟨one_ne_zero,one_ne_zero,?_⟩
    intro j
    fin_cases j <;> simp [line]
  exact h.comp (origin.slot_regular line k i)

private theorem regular_invariant (i : Fin k) : Scalar (power k) (fun x => jInvariant (parameters x i)) :=
  regular_jMap.comp (origin.slot_regular line k i)

variable {g : (power k).X → Vec m} {A : Finset ℂ}

theorem isolated_orbit_heights (Y : Subvariety (power k).X)
    (hg : ∀ i, Scalar (power k) (fun x => g x i)) (hA : ∀ a ∈ A, IsAlgebraic ℚ a)
    {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {x}, IsolatedFiber g Y x → (∀ i, IsAlgebraic ℚ (parameters x i)) →
      (∀ i, g x i ∈ cmHeckeOrbits A) →
      coordinateHeights (jInvariant ∘ parameters x) (C * (coordinateDegree (parameters x):ℝ)^ε) := by
  obtain ⟨B,hB,h⟩ := cmHeckeOrbits_height hA he
  choose d hd using fun i => isolated_scalar_degree (hg i) (g:=parameters) regular_parameter Y
  obtain ⟨D,hD⟩ := Finite.exists_le d
  choose b hb hb' using fun i => isolated_scalar_height (regular_invariant i) hg Y
  obtain ⟨M,hM⟩ := Finite.exists_le b
  let L := B * (D:ℝ)^ε
  have hL : 0 ≤ L := by positivity
  refine ⟨max M 0*(1+L),by positivity,fun {x} hx ha hv => ?_⟩
  obtain ⟨H,hH⟩ := exists_coordinateHeights ha
  let t := (coordinateDegree (parameters x):ℝ)^ε
  have ht : 1 ≤ t := Real.one_le_rpow (Nat.one_le_cast.mpr hH.degree_pos) he.le
  have hs : IsolatedFiber parameters Y x := .of_injective parameters_injective (hx.1 rfl).1
  have hu : coordinateHeights (g x) (L*t) := by
    intro i
    obtain ⟨hi,hi'⟩ := h _ (hv i)
    have hl := (hd i hs hi hH).trans (Nat.mul_le_mul_right _ (hD i))
    refine ⟨hi,hi'.mono ?_⟩
    unfold L t
    rw [mul_assoc,←Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),←Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hl) he.le) hB
  intro i
  have ha' := IsogenyHeight.invariant_algebraic (ha i)
  refine ⟨ha',(hb' i hx ha' (by positivity) hu).mono ?_⟩
  rw [mul_assoc (max M 0)]
  refine mul_le_mul ((hM i).trans (le_max_left ..)) ?_ (by positivity) (le_max_right ..)
  change 1+L*t ≤ (1+L)*t
  linarith

theorem finite_optimal_isolated_orbits (Y : Subvariety (power k).X)
    (hg : ∀ i, Scalar (power k) (fun x => g x i)) (hA : ∀ a ∈ A, IsAlgebraic ℚ a) :
    {x | point x ∈ optima (joint k).V.data.e (inside (Y : Set (power k).X)) ∧
      IsolatedFiber g Y x ∧ (∀ i, IsAlgebraic ℚ (parameters x i)) ∧ ∀ i, g x i ∈ cmHeckeOrbits A}.Finite := by
  obtain ⟨ε,he,hh⟩ := finite_optimal_of_growth_count Y (RelationBox.growth_count Y)
  obtain ⟨C,_,hc⟩ := isolated_orbit_heights Y hg hA he
  exact (hh C).subset fun x hx => ⟨hx.1,hc hx.2.1 hx.2.2.1 hx.2.2.2⟩

/-- Arithmeticity of the input implies arithmeticity of all its optimal points. -/
theorem algebraic_optimal_parameters {Y : Subvariety (power k).X}
    (hY : Chow.DefinedOverAlgebraics (power k).M.chow (Y : Set (power k).X)) {x : (power k).X}
    (hx : point x ∈ optima (joint k).V.data.e (inside (Y : Set (power k).X))) (i : Fin k) :
    IsAlgebraic ℚ (parameters x i) := by
  have hd := standard_power_optimum_defined origin k origin_stable hY hx
  have hh : IsAlgebraic ℚ (jInvariant (parameters x i)) := ModularValuation.algebraic_of_constant_invariant hd
    (i:=i) (fun y hy => congrArg (fun z => jInvariant (parameters z i)) (show y = x from hy))
  exact ModularDescent.algebraic_preimage (coord_notMem _) (fun σ => σ.fix hh)

/-- The scalar functions may still have arbitrary complex coefficients. -/
theorem finite_optimal_isolated_orbits_defined {Y : Subvariety (power k).X}
    (hY : Chow.DefinedOverAlgebraics (power k).M.chow (Y : Set (power k).X))
    (hg : ∀ i, Scalar (power k) (fun x => g x i)) (hA : ∀ a ∈ A, IsAlgebraic ℚ a) :
    {x | point x ∈ optima (joint k).V.data.e (inside (Y : Set (power k).X)) ∧
      IsolatedFiber g Y x ∧ ∀ i, g x i ∈ cmHeckeOrbits A}.Finite :=
  (finite_optimal_isolated_orbits Y hg hA).subset fun _ hx => ⟨hx.1,hx.2.1,algebraic_optimal_parameters hY hx.1,hx.2.2⟩

/-- On an arithmetic curve any one moving slot can supply the control. -/
theorem finite_optimal_moving_orbits {Y : Subvariety (power k).X} (hd : sdim Y ≤ 1)
    (hY : Chow.DefinedOverAlgebraics (power k).M.chow (Y : Set (power k).X))
    (hA : ∀ a ∈ A, IsAlgebraic ℚ a) :
    {x | point x ∈ optima (joint k).V.data.e (inside (Y : Set (power k).X)) ∧
      ∃ i, ¬ModularValuation.ConstantSlot Y i ∧ jInvariant (parameters x i) ∈ cmHeckeOrbits A}.Finite := by
  let g (i : Fin k) (x : (power k).X) (_ : Fin 1) := jInvariant (parameters x i)
  have h (i) := finite_optimal_isolated_orbits_defined (g:=g i) hY (fun _ => regular_invariant i) hA
  apply (finite_iUnion h).subset
  rintro x ⟨hx,i,hi,hv⟩
  have hn : ¬∃ c, ∀ y ∈ (Y : Set (power k).X), g i y = c := by
    rintro ⟨c,hc⟩
    exact hi ⟨c 0,fun y hy => congrFun (hc y hy) 0⟩
  exact mem_iUnion.mpr ⟨i,hx,IsolatedFiber.of_curve hd hn (hx.1 rfl),fun _ => hv⟩

end
end ZilberPink.Legendre.HeckeExcess

/-!
## Rank loss outside a projection

Suppose a coordinate projection sees all but at most one unit
of the rank loss from the generic point to an optimal point.
A positive-dimensional piece of the fiber through this point
would have defect at most that of the point. Thus the point
is isolated in the fiber, and the relative height bound applies.
-/

namespace ZilberPink.Legendre.HeckeExcess

open Set Coordinates HorizontalDimension ConjugateCount TriangleCusp DisjointCusp ModelObj Factors AffineLine
noncomputable section

variable {k m : ℕ} (e : Fin m → Fin k) {Y : Subvariety (power k).X}

/-- The rank contributed by classes missed by the projection
cannot increase under specialization. -/
private theorem relative_classes {u : Vec k} (hp : Pattern (origin.slot line k) Y u)
    {y : (power k).X} (hy : y ∈ (Y : Set (power k).X)) :
    (parameterClasses (parameters y)).ncard + (parameterClasses (u ∘ e)).ncard ≤
      (parameterClasses u).ncard + (parameterClasses (parameters y ∘ e)).ncard := by
  classical
  let v := parameters y
  obtain ⟨n,r,hn,hr⟩ := exists_relative_representatives u e
  obtain ⟨s,hs⟩ := exists_representatives (v ∘ e)
  let f := fun i : Fin k => {j | PeriodMatch (v i) (v j)}
  have ht (i j) (h : PeriodMatch (u i) (u j)) : PeriodMatch (v i) (v j) := by
    obtain ⟨G,hG,hh⟩ := hp.curve _ _ h
    obtain ⟨N,hN,hg⟩ := PeriodSquare.Graph.exists_atDet hG
    have hz := hg (hh y hy)
    have hc : CM.Correspondence N (jInvariant (v i)) (jInvariant (v j)) := hz
    exact (IsogenyHeight.periodMatch_iff_correspondence (coord_notMem _) (coord_notMem _)).mpr ⟨N,hN,hc⟩
  have hu : parameterClasses v ⊆ range (f ∘ r) ∪ range (f ∘ e ∘ s) := by
    rintro _ ⟨i,hi,rfl⟩
    have hi' : u i ∉ exceptional := fun h => hi ((show v i = u i from hp.fixed i h y hy).symm ▸ h)
    rcases hr i hi' with ⟨j,hj⟩ | ⟨j,hj⟩
    · have hj' := ht _ _ hj
      obtain ⟨b,hb⟩ := hs j (fun hc => hi (IsogenyHeight.exceptional_of_match hc (coord_notMem _) hj'))
      exact .inr ⟨b,(same_class_iff (periods v) _ _).mpr (Related.trans hb hj')⟩
    exact .inl ⟨j,(same_class_iff (periods v) _ _).mpr (ht _ _ hj)⟩
  have hcard (l : ℕ) (F : Fin l → Set (Fin k)) : (range F).ncard ≤ l := by
    rw [←image_univ]
    exact (ncard_image_le finite_univ).trans_eq (by simp)
  have hl := (ncard_le_ncard hu ((finite_range _).union (finite_range _))).trans
    ((ncard_union_le _ _).trans (add_le_add (hcard _ _) (hcard _ _)))
  unfold v at hl
  omega

theorem projection_loss {x : (power k).X} (hx : x ∈ (Y : Set (power k).X)) :
    (joint m).V.data.a (project e Y) - (joint m).V.pointOrbitRank (projection e x) ≤
      (joint k).V.data.a Y - (joint k).V.pointOrbitRank x := by
  let f := origin.slot line k
  obtain ⟨t,_,hp,hd⟩ := (ordinary_decomposition k).domain_pattern (origin.slot_regular line k) Y
  let u := parameters t
  have hh : Pattern (f ∘ e) Y (u ∘ e) := ⟨fun i => hp.fixed (e i),fun i j => hp.curve (e i) (e j)⟩
  let h := projection_regular e
  obtain ⟨y,hy,hmax⟩ := (((joint m).V.pullback h).domain_isGreatest Y).1
  have he : (joint m).V.pointOrbitRank (projection e y) = (joint m).V.data.a (project e Y) :=
    hmax.trans ((joint m).V.pullback_ranks h (power m).smooth Y).2
  have ha : (parameterClasses (parameters y ∘ e)).ncard ≤ (parameterClasses (u ∘ e)).ncard := hh.classes_le hy
  have hb := relative_classes e hp hx
  rw [←he,hd,rank_ordinary,rank_ordinary,rank_ordinary,projection_values,projection_values]
  change ((parameterClasses (parameters y ∘ e)).ncard:ℤ) - (parameterClasses (parameters x ∘ e)).ncard ≤
    (parameterClasses u).ncard - ((parameterClasses (parameters x)).ncard:ℤ)
  change (parameterClasses (parameters x)).ncard + (parameterClasses (u ∘ e)).ncard ≤
    (parameterClasses u).ncard + (parameterClasses (parameters x ∘ e)).ncard at hb
  omega

private theorem invariant_rank_eq {x y : (power k).X} (h : Invariants x = Invariants y) :
    (joint k).V.pointOrbitRank x = (joint k).V.pointOrbitRank y := by
  have hu (t : (power k).X) (i : Fin k) : parameters t i ∉ twice := coord_notMem _
  have hv (t : (power k).X) (i : Fin k) := PlaneGraph.mem_pick (hu t i)
  have hp (t : (power k).X) (i : Fin k) : 0 < (periods (parameters t) i).im :=
    (Patch.pick _).positive_value (hv t i)
  have hh (i : Fin k) : Delta.J (periods (parameters x) i) = Delta.J (periods (parameters y) i) :=
    add_right_cancel ((Delta.J_patch _ (hv x i)).trans ((congrFun h i).trans (Delta.J_patch _ (hv y i)).symm))
  have he := classes_eq_of_J_eq (hp x) (hp y) hh
  rw [classes_periods _ (hu x),classes_periods _ (hu y)] at he
  rw [rank_ordinary,rank_ordinary]
  exact congrArg (fun C : Set (Set (Fin k)) => (C.ncard:ℤ)) he

/-- Generic rank loss minus the loss already visible on the projection. -/
def residualLoss (Y : Subvariety (power k).X) (x : (power k).X) : ℤ :=
  ((joint k).V.data.a Y - (joint k).V.pointOrbitRank x) -
    ((joint m).V.data.a (project e Y) - (joint m).V.pointOrbitRank (projection e x))

theorem isolated_of_residualLoss {x : (power k).X}
    (hx : point x ∈ optima (joint k).V.data.e (inside (Y : Set (power k).X)))
    (hl : residualLoss e Y x ≤ 1) : IsolatedFiber (fun t => Invariants t ∘ e) Y x := by
  refine ⟨singleton_subset_iff.mpr ⟨hx.1 rfl,rfl⟩,fun W hw hh => ?_⟩
  obtain ⟨y,hy,he⟩ := ((joint k).V.domain_isGreatest W).1
  have hr : (joint m).V.pointOrbitRank (projection e y) = (joint m).V.pointOrbitRank (projection e x) := by
    apply invariant_rank_eq
    rw [project_invariants,project_invariants]
    exact (hw hy).2
  have hp := projection_loss e (hw hy).1
  rw [hr,he] at hp
  have ht := hx.2 W (hw.trans inter_subset_left) hh
  rw [(joint k).V.source_defect_point,Variation.source_defect_sdim] at ht
  have hd := sdim_strictMono (power k).smooth.1 hh
  rw [(power k).point_dim] at hd
  unfold residualLoss at hl
  omega

theorem finite_optimal_residual_one
    (hY : Chow.DefinedOverAlgebraics (power k).M.chow (Y : Set (power k).X))
    {A : Finset ℂ} (hA : ∀ a ∈ A, IsAlgebraic ℚ a) :
    {x | point x ∈ optima (joint k).V.data.e (inside (Y : Set (power k).X)) ∧
      residualLoss e Y x ≤ 1 ∧ ∀ i, jInvariant (parameters x (e i)) ∈ cmHeckeOrbits A}.Finite := by
  let g := fun x : (power k).X => Invariants x ∘ e
  have hg (i) : Scalar (power k) (fun x => g x i) := regular_jMap.comp (origin.slot_regular line k (e i))
  exact (finite_optimal_isolated_orbits_defined hY hg hA).subset
    fun _ hx => ⟨hx.1,isolated_of_residualLoss e hx.1 hx.2.1,hx.2.2⟩

end
end ZilberPink.Legendre.HeckeExcess
