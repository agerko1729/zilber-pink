import ZilberPink.ModularIndices.Envelopes
import ZilberPink.ModularOrbits.Fibers

/-!
# Height growth for repeated algebraic coordinates

For a fixed input, small height growth for the invariant of each
repeated non-CM algebraic constant gives finiteness. The unfrozen
coordinates need no height bounds.
-/

/-! ## A height test on repeated non-CM algebraic constants -/

namespace ZilberPink.Legendre.HeckeExcess.Orbit
open Set Coordinates HorizontalDimension TriangleCusp DisjointCusp AffineLine ConjugateCount IsogenyHeight IncidenceCount
open private coord_degree from ZilberPink.ModularOrbits.Counting
noncomputable section
variable {k : ℕ}

/-- The minimal polynomial of a transcendental coordinate is zero
and contributes degree zero. -/
def maxDegree (v : Vec k) : ℕ := Finset.univ.sup fun i => (minpoly ℚ (v i)).natDegree

def growthExponent (k : ℕ) : ℝ := 1/((↑(k + Cuts.cost (k*4)) : ℝ)+1)

theorem growthExponent_pos (k : ℕ) : 0 < growthExponent k := by unfold growthExponent; positivity

private theorem exponent_anti : Antitone growthExponent := by
  have h : Monotone Cuts.cost := monotone_nat_of_le_succ fun n => by
    rw [Cuts.cost]
    split_ifs with hn
    · simp [hn,Cuts.cost]
    omega
  intro m k hk
  unfold growthExponent
  exact one_div_le_one_div_of_le (by positivity) (add_le_add_left
    (Nat.cast_le.mpr (Nat.add_le_add hk (h (Nat.mul_le_mul_right 4 hk)))) _)

private def shortTuple (C : ℝ) (k : ℕ) (x : (power k).X) : Prop :=
  ∀ i, IsAlgebraic ℚ (parameters x i) ∧ (parameters x i ∉ exceptional →
    HeightAtMost (minpoly ℚ (jInvariant (parameters x i)))
      (C * (coordinateDegree (parameters x) : ℝ)^growthExponent k))

/-- CM invariant heights already satisfy the required subpower bound. -/
private theorem finite_shortTuple (C : ℝ) (k : ℕ) (Y : Subvariety (power k).X) :
    {x : (power k).X | point x ∈ optima (joint k).V.data.e (inside (Y : Set _)) ∧ shortTuple C k x}.Finite := by
  obtain ⟨D,hD,h⟩ := CM.singular_height_subpower _ (growthExponent_pos k)
  apply (finite_optimal_of_growth_bound Y (RelationBox.growth_bound Y) (max C D)).subset
  rintro x ⟨ho,hx⟩
  have ha (i) := (hx i).1
  refine ⟨ho,fun i => ⟨invariant_algebraic (ha i),?_⟩⟩
  by_cases hi : parameters x i ∈ exceptional
  · obtain ⟨_,hh⟩ := h (jInvariant (parameters x i)) (by rw [Andre.singular_eq]; exact ⟨_,hi,rfl⟩)
    have hd := (coord_degree (v:=jInvariant ∘ parameters x) (fun i => invariant_algebraic (ha i)) i).trans
      (invariant_tuple_degree ha)
    exact hh.mono (mul_le_mul (le_max_right ..)
      (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr hd) (growthExponent_pos k).le)
      (by positivity) (hD.trans (le_max_right ..)))
  exact ((hx i).2 hi).mono (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))

/-- Bound the invariant heights of repeated algebraic non-CM constant slots.
The degree is that of the joint tuple of those slots and the CM constants. -/
def RepeatedGrowth (C : ℝ) (Z : Subvariety (power k).X) : Prop :=
  ∀ x ∈ (Z : Set (power k).X),
    let S := arithmeticSlots Z x
    ∀ i ∈ S, parameters x i ∉ exceptional →
      HeightAtMost (minpoly ℚ (jInvariant (parameters x i)))
        (C * (coordinateDegree (parameters (projection (places S) x)) : ℝ)^growthExponent (Nat.card ↥S))

theorem finite_optima_repeated_growth {X : Set (power k).X} (hX : IsClosed X) (C : ℝ) :
    {Z ∈ optima (joint k).V.data.e (inside X) | RepeatedGrowth C Z}.Finite := by
  refine (finite_of_arithmeticSlots hX (shortTuple C) (finite_shortTuple C)).subset ?_
  rintro Z ⟨ho,h⟩
  refine ⟨ho,fun x hx i => ?_⟩
  let S := arithmeticSlots Z x
  rw [show parameters (projection (places S) x) i = parameters x (places S i) from
    congrFun (projection_values _ x) i]
  exact ⟨algebraic_of_mem_arithmeticSlots (places_mem S i),h x hx _ (places_mem S i)⟩

/-- For an optimal point one may instead use the largest individual degree
of *all* the algebraic coordinates, testing all their non-CM invariants. -/
def AlgebraicGrowth (C : ℝ) (v : Vec k) : Prop :=
  ∀ i, IsAlgebraic ℚ (v i) → v i ∉ exceptional →
    HeightAtMost (minpoly ℚ (jInvariant (v i))) (C * (1+(maxDegree v : ℝ))^growthExponent k)

theorem finite_optimal_algebraic_growth {X : Set (power k).X} (hX : IsClosed X) (C : ℝ) :
    {x : (power k).X | point x ∈ optima (joint k).V.data.e (inside X) ∧
      AlgebraicGrowth C (parameters x)}.Finite := by
  let D := max C 0 * (2:ℝ)^growthExponent k
  have hi : Function.Injective (point : (power k).X → Subvariety (power k).X) :=
    fun x _ he => he.le (mem_singleton x)
  refine ((finite_of_selected_slots hX (shortTuple D) (finite_shortTuple D)).preimage hi.injOn).subset ?_
  rintro x ⟨ho,hx⟩
  refine ⟨ho,?_⟩
  intro y hy
  change y = x at hy
  subst y
  let S := {i | IsAlgebraic ℚ (parameters x i)}
  let v := parameters (projection (places S) x)
  refine ⟨S,fun _ h => algebraic_of_mem_arithmeticSlots h,fun _ h => h,?_⟩
  have he (j) : v j = parameters x (places S j) := congrFun (projection_values _ x) j
  have ha (j) : IsAlgebraic ℚ (v j) := (he j).symm ▸ (places_mem S j)
  obtain ⟨_,hh⟩ := exists_coordinateHeights ha
  have hd : 1 ≤ (coordinateDegree v:ℝ) := Nat.one_le_cast.mpr hh.degree_pos
  have hu : maxDegree (parameters x) ≤ coordinateDegree v := by
    refine Finset.sup_le fun i _ => ?_
    by_cases hi : i ∈ S
    · obtain ⟨j,rfl⟩ := exists_place hi
      rw [←he j]
      exact coord_degree ha j
    rw [minpoly.eq_zero (fun h => hi h.isAlgebraic),Polynomial.natDegree_zero]
    exact Nat.zero_le _
  have hm : Nat.card ↥S ≤ k := by
    rw [Nat.card_coe_set_eq]
    simpa using ncard_le_card S
  let t := (coordinateDegree v:ℝ)^growthExponent (Nat.card ↥S)
  have hl : (1+(maxDegree (parameters x):ℝ))^growthExponent k ≤ (2:ℝ)^growthExponent k*t := calc
    _ ≤ (2*(coordinateDegree v:ℝ))^growthExponent k := Real.rpow_le_rpow (by positivity)
      (by have := (Nat.cast_le (α:=ℝ)).mpr hu; linarith) (growthExponent_pos _).le
    _ ≤ _ := by
      rw [Real.mul_rpow (by positivity) (by positivity)]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hd (exponent_anti hm)) (by positivity)
  intro j
  refine ⟨ha j,fun hcm => ?_⟩
  have hj := hx (places S j) (places_mem S j)
  rw [←he j] at hj
  refine (hj hcm).mono ?_
  change _ ≤ D*t
  rw [show D*t = max C 0 * ((2:ℝ)^growthExponent k*t) from mul_assoc ..]
  exact mul_le_mul (le_max_left ..) hl (by positivity) (le_max_right ..)

end
end ZilberPink.Legendre.HeckeExcess.Orbit

/-!
## Isolated fibers on arbitrary complex Legendre inputs

Only the values of the regular functions defining the fiber need to be
algebraic. At its isolated points, transcendental matches have uniformly
bounded index and algebraic coordinates inherit the height estimate.
-/

namespace ZilberPink.Legendre.HeckeExcess
open Set Coordinates HorizontalDimension TriangleCusp AffineLine ConjugateCount IsogenyHeight
open private regular_invariant from ZilberPink.ModularOrbits.Fibers
open private coord_degree from ZilberPink.ModularOrbits.Counting
noncomputable section

variable {k m : ℕ}

private theorem invariant_degree {u : ℂ} (hu : IsAlgebraic ℚ u) :
    (minpoly ℚ (jInvariant u)).natDegree ≤ (minpoly ℚ u).natDegree := by
  let v : Vec 1 := fun _ => u
  have hd := coord_degree (v:=jInvariant ∘ v) (fun _ => invariant_algebraic hu) 0
  refine hd.trans ((invariant_tuple_degree (v:=v) (fun _ => hu)).trans_eq ?_)
  rw [coordinateDegree,show range v = {u} from range_const,IntermediateField.adjoin.finrank hu.isIntegral]

/-- The height bound on the regular tuple uses only the maximum degree
of the algebraic Legendre slots. No degree cutoff is imposed. -/
theorem finite_optimal_isolated_growth_complex (Y : Subvariety (power k).X)
    {g : (power k).X → Vec m} (hg : ∀ i, Scalar (power k) (fun x => g x i)) (C : ℝ) :
    {x | point x ∈ optima (joint k).V.data.e (inside (Y : Set (power k).X)) ∧ IsolatedFiber g Y x ∧
      coordinateHeights (g x) (C*(1+(Orbit.maxDegree (parameters x):ℝ))^Orbit.growthExponent k)}.Finite := by
  choose b hb h using fun i => isolated_scalar_height (regular_invariant i) hg Y
  obtain ⟨D,hD⟩ := Finite.exists_le b
  refine (Orbit.finite_optimal_algebraic_growth Y.isClosed (max D 0*(1+max C 0))).subset ?_
  rintro x ⟨hx,hi,hh⟩
  refine ⟨hx,fun i ha _ => ?_⟩
  let t := (1+(Orbit.maxDegree (parameters x):ℝ))^Orbit.growthExponent k
  have ht : 1 ≤ t := Real.one_le_rpow (le_add_of_nonneg_right (by positivity)) (Orbit.growthExponent_pos _).le
  have hu : coordinateHeights (g x) (max C 0*t) := fun j =>
    ⟨(hh j).1,(hh j).2.mono (mul_le_mul_of_nonneg_right (le_max_left ..) (zero_le_one.trans ht))⟩
  refine (h i hi (invariant_algebraic ha) (by positivity) hu).mono ?_
  change b i*(1+max C 0*t) ≤ max D 0*(1+max C 0)*t
  rw [mul_assoc]
  exact mul_le_mul ((hD i).trans (le_max_left ..)) (by linarith) (by positivity) (le_max_right ..)

variable (e : Fin m → Fin k) (Y : Subvariety (power k).X) {A : Finset ℂ}

/-- Only the projected slots must be CM or isogenous to one of the
prescribed algebraic invariants. Both the remaining slots and the
equations of the input may be transcendental. -/
theorem finite_optimal_isolated_projection_complex (hA : ∀ a ∈ A, IsAlgebraic ℚ a) :
    {x | point x ∈ optima (joint k).V.data.e (inside (Y : Set (power k).X)) ∧
      IsolatedFiber (fun y => Invariants y ∘ e) Y x ∧
      ∀ i, jInvariant (parameters x (e i)) ∈ cmHeckeOrbits A}.Finite := by
  obtain ⟨C,hC,h⟩ := cmHeckeOrbits_height hA (Orbit.growthExponent_pos k)
  refine (finite_optimal_isolated_growth_complex Y
    (g:=fun y => Invariants y ∘ e) (fun i => regular_invariant (e i)) C).subset ?_
  rintro x ⟨hx,hi,hh⟩
  refine ⟨hx,hi,fun i => ?_⟩
  obtain ⟨ha,hb⟩ := h _ (hh i)
  have hu := ModularDescent.algebraic_preimage (coord_notMem _) (fun σ => σ.fix ha)
  have hd : (minpoly ℚ (jInvariant (parameters x (e i)))).natDegree ≤ Orbit.maxDegree (parameters x) :=
    (invariant_degree hu).trans (Finset.le_sup (f:=fun j => (minpoly ℚ (parameters x j)).natDegree) (Finset.mem_univ _))
  exact ⟨ha,hb.mono (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
    ((Nat.cast_le.mpr hd).trans (le_add_of_nonneg_left zero_le_one)) (Orbit.growthExponent_pos _).le) hC)⟩

theorem finite_optimal_residual_one_complex (hA : ∀ a ∈ A, IsAlgebraic ℚ a) :
    {x | point x ∈ optima (joint k).V.data.e (inside (Y : Set (power k).X)) ∧
      residualLoss e Y x ≤ 1 ∧ ∀ i, jInvariant (parameters x (e i)) ∈ cmHeckeOrbits A}.Finite :=
  (finite_optimal_isolated_projection_complex e Y hA).subset
    fun _ hx => ⟨hx.1,isolated_of_residualLoss e hx.1 hx.2.1,hx.2.2⟩

theorem finite_optimal_moving_orbits_complex (hd : sdim Y ≤ 1) (hA : ∀ a ∈ A, IsAlgebraic ℚ a) :
    {x | point x ∈ optima (joint k).V.data.e (inside (Y : Set (power k).X)) ∧
      ∃ i, ¬ModularValuation.ConstantSlot Y i ∧ jInvariant (parameters x i) ∈ cmHeckeOrbits A}.Finite := by
  apply (finite_iUnion fun i : Fin k =>
    finite_optimal_isolated_projection_complex (fun _ : Fin 1 => i) Y hA).subset
  rintro x ⟨hx,i,hi,hv⟩
  refine mem_iUnion_of_mem i ⟨hx,IsolatedFiber.of_curve hd ?_ (hx.1 rfl),fun _ => hv⟩
  rintro ⟨c,hc⟩
  exact hi ⟨c 0,fun y hy => congrFun (hc y hy) 0⟩

end
end ZilberPink.Legendre.HeckeExcess
