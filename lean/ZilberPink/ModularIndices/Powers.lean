import ZilberPink.ModularIndices.Relations
import ZilberPink.Geometric.PeriodZero

/-!
# Source optima on a level set of a sum of powers of modular invariants

The input has source defect at most two. The exponents are distinct
powers of two. A proper optimum with a repeated algebraic non-CM
constant has moving defect zero and just one non-CM class of
constants. Isolating the largest exponent in that class gives a
height bound with any positive power of the joint degree.

Compare Habegger–Pila on asymmetric curves and Pazuki on heights
of isogenous elliptic curves. See the modular guide for the scope
and relation to broader results on modular triples.
-/

/-! ## The constant and moving coordinates in defect at most one -/

namespace ZilberPink.Legendre.HeckeExcess.Orbit

open Set Coordinates DisjointCusp TriangleCusp ModelObj Factors AffineLine IsogenyHeight
open private split constantClasses orbits orbit orbit_eq from ZilberPink.ModularOrbits.ConstantFactors
open private walls walls_closed from ZilberPink.ModularIndices.Bounds
open private generic_arithmetic from ZilberPink.ModularIndices.Envelopes

noncomputable section

variable {k m : ℕ} {W : Subvariety (power k).X} {x : (power k).X} {i : Fin k}

/-- In defect at most one, one repeated ordinary algebraic constant
exhausts the stationary contribution. -/
theorem one_class_split (hd : (joint k).V.data.e W ≤ 1) (hx : x ∈ (W : Set (power k).X))
    (hi : i ∈ arithmeticSlots W x) (hn : parameters x i ∉ exceptional) :
    movingDefect W = 0 ∧ arithmeticSlots W x = frozen W ∧
      ∀ j ∈ frozen W, parameters x j ∉ exceptional → PeriodMatch (parameters x i) (parameters x j) := by
  let a : (power 0).X := Classical.arbitrary _
  have ha : orbits (parameters a) = ∅ := eq_empty_of_forall_notMem fun _ ⟨j, _, _⟩ => Fin.elim0 j
  have he := split a hx
  rw [defect_on_slice a W (fun _ _ _ ⟨j, _⟩ => Fin.elim0 j), ha, empty_union] at he
  let C := constantClasses W x
  have hc : C.Finite := (toFinite _).image _
  have hv : orbit (parameters x i) ∈ C := ⟨i, ⟨hi.1, hn⟩, rfl⟩
  have hp := (ncard_pos hc).mpr ⟨_, hv⟩
  have hm : 0 ≤ movingDefect W := nonneg (moving W)
  change (joint k).V.data.e W = (C.ncard:ℤ) + movingDefect W at he
  have hh : C = {orbit (parameters x i)} :=
    (eq_of_subset_of_ncard_le (singleton_subset_iff.mpr hv) (by rw [ncard_singleton]; omega) hc).symm
  have h (j) (hj : j ∈ frozen W) (ho : parameters x j ∉ exceptional) :
      PeriodMatch (parameters x i) (parameters x j) := by
    have ht : orbit (parameters x j) ∈ C := ⟨j, ⟨hj, ho⟩, rfl⟩
    exact orbit_eq.mp (mem_singleton_iff.mp (hh ▸ ht)).symm
  refine ⟨by omega, subset_antisymm (fun _ h' => h'.1) ?_, h⟩
  intro j hj
  by_cases heq : j = i
  · rwa [heq]
  by_cases hcm : parameters x j ∈ exceptional
  · exact ⟨hj, .inl hcm⟩
  have hr := h j hj hcm
  exact ⟨hj, .inr ⟨(hr.algebraic_iff (coord_notMem _) (coord_notMem _)).mp
    (algebraic_of_mem_arithmeticSlots hi), i, hi.1, heq, Related.symm hr⟩⟩

/-- On any selection of moving slots, the special projection closures
of optima belong to a finite list. -/
theorem finite_special_projections {X : Set (power k).X} (hX : IsClosed X) (e : Fin m → Fin k) :
    (project e '' {Z ∈ optima (joint k).V.data.e (inside X) |
      (∀ j, e j ∉ frozen Z) ∧ (joint m).V.data.e (project e Z) = 0}).Finite := by
  obtain ⟨N, hN⟩ := transcendental_index_bound hX
  letI := (power m).M.noetherian
  apply (finite_iUnion fun T : Set (Fin m × Fin m) =>
    finite_maximalMembers_inside (walls_closed N T)).subset
  rintro _ ⟨Z, ⟨ho, hf, he⟩, rfl⟩
  obtain ⟨y, hy, ha, hg⟩ := generic_arithmetic Z
  let u := parameters y ∘ e
  let T := {p : Fin m × Fin m | PeriodMatch (u p.1) (u p.2)}
  have ht (j) : ¬ IsAlgebraic ℚ (u j) := fun h => hf j (ha _ h)
  have hw : (project e Z : Set (power m).X) ⊆ walls N T := by
    apply closure_minimal _ (walls_closed N T)
    rintro _ ⟨z, hz, rfl⟩
    refine mem_iInter₂.mpr fun p h => ?_
    let n := matchIndex (u p.1) (u p.2)
    obtain ⟨hp, hr⟩ := matchIndex_spec (coord_notMem _) (coord_notMem _) h
    have hall (t : (power k).X) (hzt : t ∈ (Z : Set (power k).X)) :
        CM.Correspondence n (jInvariant (parameters t (e p.1))) (jInvariant (parameters t (e p.2))) :=
      hg _ _ n hp hr ((DisjointCusp.stable k).le_envelope Z hzt)
    have hn : n ≤ N := hN Z ho _ _ (fun t hzt =>
      (periodMatch_iff_correspondence (coord_notMem _) (coord_notMem _)).mpr ⟨n, hp, hall t hzt⟩)
      ⟨y, hy, .inl (ht _)⟩ y hy
    refine mem_iUnion₂.mpr ⟨n, ⟨hp, hn⟩, ?_⟩
    change CM.Correspondence n _ _
    rw [show parameters (projection e z) = parameters z ∘ e from projection_values _ _]
    exact hall z hz
  refine mem_iUnion_of_mem T ⟨hw, fun A hA hle => ?_⟩
  obtain ⟨t, htA, hmax⟩ := ((joint m).V.domain_isGreatest A).1
  have hcl : (parameterClasses (parameters t)).ncard ≤ (parameterClasses u).ncard := by
    refine parameterClasses_mono (fun j _ h => ht j (exceptional_algebraic h)) ?_
    intro a b _ _ h
    obtain ⟨n, hn, ht'⟩ := mem_iUnion₂.mp (mem_iInter₂.mp (hA htA) (a, b) h)
    exact (periodMatch_iff_correspondence (coord_notMem _) (coord_notMem _)).mpr ⟨n, hn.1, ht'⟩
  have hrank := ((joint m).V.domain_isGreatest (project e Z)).2
    ⟨projection e y, subset_closure ⟨y, hy, rfl⟩, rfl⟩
  rw [(ordinary_decomposition m).rank, projection_values] at hrank
  rw [(ordinary_decomposition m).rank] at hmax
  change ((parameterClasses u).ncard:ℤ) ≤ _ at hrank
  change ((parameterClasses (parameters t)).ncard:ℤ) = _ at hmax
  rw [Variation.source_defect_sdim] at he
  have hd := dimension_ordinary A
  have hh := sdim_strictMono (power m).smooth.1 hle
  omega

private theorem places_sum (S : Set (Fin k)) (f : Fin k → ℂ) :
    (∑ i, f (places S i)) + (∑ i, f (places Sᶜ i)) = ∑ i, f i := by
  classical
  let E := ((Finite.equivFin S).symm.sumCongr (Finite.equivFin ↥Sᶜ).symm).trans (Equiv.Set.sumCompl S)
  have h := E.sum_comp f
  rw [Fintype.sum_sum_type] at h
  exact h

private def powers (q : Fin k → ℕ) (u : (power k).X) := ∑ i, Invariants u i ^ q i

private theorem powers_closed (q : Fin k → ℕ) (c : ℂ) : IsClosed {u | powers q u = c} := by
  have h := closed_test ((∑ i, MvPolynomial.X i ^ q i) - MvPolynomial.C c)
  simpa only [powers, map_sub, map_sum, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_eq_zero] using h

private theorem powers_project (q : Fin k → ℕ) (e : Fin m → Fin k) (u : (power k).X) :
    powers (q ∘ e) (projection e u) = ∑ j, Invariants u (e j) ^ q (e j) := by
  unfold powers
  rw [project_invariants]
  rfl

/-- A separated power sum on the input has only finitely many possible
stationary contributions on proper optima with a repeated ordinary
algebraic constant. -/
theorem exists_frozen_sums (Y : Subvariety (power k).X) (hy : (joint k).V.data.e Y ≤ 2)
    (q : Fin k → ℕ) (c : ℂ)
    (he : ∀ x ∈ (Y : Set (power k).X), ∑ i, jInvariant (parameters x i) ^ q i = c) :
    ∃ A : Set ℂ, A.Finite ∧ ∀ W ∈ optima (joint k).V.data.e (inside (Y : Set (power k).X)), W < Y →
      ∀ x ∈ (W : Set (power k).X), ∀ i ∈ arithmeticSlots W x, parameters x i ∉ exceptional →
        (∀ j ∈ arithmeticSlots W x, parameters x j ∉ exceptional → PeriodMatch (parameters x i) (parameters x j)) ∧
        (∑ j, jInvariant (parameters x (places (arithmeticSlots W x) j)) ^ q (places (arithmeticSlots W x) j)) ∈ A := by
  let g (S : Set (Fin k)) (T : Subvariety (power (Nat.card ↥Sᶜ)).X) :=
    c - powers (q ∘ places Sᶜ) T.isIrreducible.nonempty.choose
  have hf := finite_iUnion fun S : Set (Fin k) => (finite_special_projections Y.isClosed (places Sᶜ)).image (g S)
  refine ⟨_, hf, fun W hW hlt x hx i hi hn => ?_⟩
  have hd := hW.2 Y Subset.rfl hlt
  obtain ⟨hm, hs, hr⟩ := one_class_split (by omega) hx hi hn
  rw [hs]
  refine ⟨hr, mem_iUnion_of_mem (frozen W) ?_⟩
  let S := frozen W
  let e := places Sᶜ
  let T := project e W
  refine ⟨T, ⟨W, ⟨hW, places_mem Sᶜ, hm⟩, rfl⟩, ?_⟩
  let b := ∑ j, Invariants x (places S j) ^ q (places S j)
  have ht : (T : Set (power (Nat.card ↥Sᶜ)).X) ⊆ {u | powers (q ∘ e) u = c - b} := by
    apply closure_minimal _ (powers_closed _ _)
    rintro _ ⟨y, hwy, rfl⟩
    change powers (q ∘ e) (projection e y) = c - b
    rw [powers_project]
    have hsum := places_sum S (fun j => Invariants y j ^ q j)
    have hb : (∑ j, Invariants y (places S j) ^ q (places S j)) = b :=
      Finset.sum_congr rfl fun j _ => congrArg (· ^ q (places S j)) (frozen_agree hwy hx (places_mem S j))
    rw [hb] at hsum
    exact eq_sub_of_add_eq' (hsum.trans (he y (hW.1 hwy)))
  change c - powers (q ∘ e) T.isIrreducible.nonempty.choose = b
  rw [ht T.isIrreducible.nonempty.choose_spec, sub_sub_cancel]

end
end ZilberPink.Legendre.HeckeExcess.Orbit

/-! ## Heights in a sum with exponents that are distinct powers of two -/

namespace ZilberPink.Legendre.HeckeExcess.Orbit
open Coordinates Set Precision.LineApprox ConjugateCount IncidenceCount
open private CM.Node.ah_nonneg CM.Node.ah_pow CM.Node.ah_sub from ZilberPink.Elliptic.Model
open private log_bound coord_degree from ZilberPink.ModularOrbits.Counting
noncomputable section

variable {k : ℕ} {K : IntermediateField ℚ ℂ} [NumberField K]

/-- Isolating one term costs at most one unit of logarithmic height
per subtracted term. -/
private theorem term_height (v : Fin k → K) (i : Fin k) :
    absoluteHeight (v i) ≤ absoluteHeight (∑ j, v j) + (k-1 : ℕ) +
      ∑ j ∈ Finset.univ.erase i, absoluteHeight (v j) := by
  have h (S : Finset (Fin k)) (z : K) :
      absoluteHeight (z - ∑ j ∈ S, v j) ≤ absoluteHeight z + S.card + ∑ j ∈ S, absoluteHeight (v j) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert j S hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj, Finset.card_insert_of_notMem hj, Nat.cast_add, Nat.cast_one,
        add_comm (v j), ←sub_sub]
      linarith only [ih, CM.Node.ah_sub (z - ∑ l ∈ S, v l) (v j)]
  specialize h (Finset.univ.erase i) (∑ j, v j)
  rwa [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin,
    show (∑ j, v j) - ∑ j ∈ Finset.univ.erase i, v j = v i from
      sub_eq_iff_eq_add.mpr (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm] at h

private theorem lower_powers (e : Fin k → ℕ) (he : Function.Injective e) (n : ℕ)
    (S : Finset (Fin k)) (hS : ∀ i ∈ S, e i < n) :
    ∑ j ∈ S, (2:ℝ)^e j ≤ 2^n-1 := by
  have h : S.image e ⊆ Finset.range n := by
    rintro m hm
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hm
    exact Finset.mem_range.mpr (hS j hj)
  calc
    _ = ∑ m ∈ S.image e, (2:ℝ)^m := (Finset.sum_image he.injOn).symm
    _ ≤ ∑ m ∈ Finset.range n, (2:ℝ)^m := Finset.sum_le_sum_of_subset_of_nonneg h (by intros; positivity)
    _ = _ := by rw [geom_sum_eq (by norm_num : (2:ℝ) ≠ 1)]; norm_num

/-- With height bounds H on a block and R off it, the other powers in the
block cost at most (2^(e i) - 1)H for its last index i. -/
private theorem largest_power (e : Fin k → ℕ) (he : Function.Injective e)
    (v : Fin k → K) {S : Finset (Fin k)} {i : Fin k} (hi : ∀ j ∈ S, e j ≤ e i)
    {H R : ℝ} (hH : 0 ≤ H) (hR : 0 ≤ R)
    (h : ∀ j ∈ S, absoluteHeight (v j) ≤ H) (hr : ∀ j ∉ S, absoluteHeight (v j) ≤ R) :
    (2:ℝ)^e i * absoluteHeight (v i) ≤ absoluteHeight (∑ j, v j ^ (2 ^ e j)) + (k-1 : ℕ) +
      (2^e i - 1)*H + (∑ j, (2:ℝ)^e j)*R := by
  let P := Finset.univ.erase i
  let T := S.erase i
  have hTP : T ⊆ P := Finset.erase_subset_erase i (Finset.subset_univ _)
  have upper (A : Finset (Fin k)) (r : ℝ) (ha : ∀ j ∈ A, absoluteHeight (v j) ≤ r) :
      ∑ j ∈ A, (2:ℝ)^e j * absoluteHeight (v j) ≤ (∑ j ∈ A, (2:ℝ)^e j)*r := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (ha j hj) (by positivity)
  have ht := lower_powers e he (e i) T fun j hj =>
    lt_of_le_of_ne (hi j (Finset.mem_erase.mp hj).2) fun eq => (Finset.mem_erase.mp hj).1 (he eq)
  have h₁ := (upper T H fun j hj => h j (Finset.mem_erase.mp hj).2).trans
    (mul_le_mul_of_nonneg_right ht hH)
  have h₂ : ∑ j ∈ P \ T, (2:ℝ)^e j * absoluteHeight (v j) ≤ (∑ j, (2:ℝ)^e j)*R := by
    refine (upper _ _ ?_).trans (mul_le_mul_of_nonneg_right
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intros; positivity)) hR)
    intro j hj
    obtain ⟨hj, hj'⟩ := Finset.mem_sdiff.mp hj
    exact hr j fun hjs => hj' (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1, hjs⟩)
  have h₃ := term_height (fun j => v j ^ (2 ^ e j)) i
  simp only [CM.Node.ah_pow, Nat.cast_pow, Nat.cast_ofNat] at h₃
  rw [← Finset.sum_sdiff hTP] at h₃
  linarith only [h₁, h₂, h₃]

private theorem absorb_height_log {B H : ℝ} (hB : 0 < B) (hH : 0 ≤ H) :
    B * Real.log (2+2*H) ≤ H/2 + 1 + B * Real.log (4*B) := by
  have h := Real.log_le_sub_one_of_pos (show 0 < (2+2*H)/(4*B) by positivity)
  rw [Real.log_div (by positivity) (by positivity)] at h
  have h' := (le_div_iff₀ (by positivity : 0 < 4*B)).mp (h.trans (sub_le_self _ zero_le_one))
  linarith

/-- If the weighted sum has height at most a times a positive power of the
joint degree, the same exponent suffices for each invariant. Only the non-CM
slots must belong to one isogeny class. -/
theorem power_height_of_growth (e : Fin k → ℕ) (he : Function.Injective e) (a : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : Vec k, (∀ i, IsAlgebraic ℚ (v i)) →
      (∀ i j, v i ∉ Andre.singular → v j ∉ Andre.singular → relatedJ (v i) (v j)) →
      HeightAtMost (minpoly ℚ (∑ i, v i ^ (2 ^ e i))) (a * (coordinateDegree v : ℝ)^ε) →
      coordinateHeights v (C * (coordinateDegree v : ℝ)^ε) := by
  classical
  obtain ⟨C, hC, hc⟩ := related_height_difference
  obtain ⟨M, hM, hm⟩ := CM.singular_height_subpower ε hε
  let Q := ∑ i, (2:ℝ)^e i
  let B := 1 + Q*C
  have hB : 1 ≤ B := le_add_of_nonneg_right (mul_nonneg (Finset.sum_nonneg (by intros; positivity)) hC)
  let T := 2*(a + (k-1 : ℕ) + Q*M + B*(1+ε⁻¹) + 1 + B*Real.log (4*B))
  refine ⟨max M T, hM.trans (le_max_left ..), fun v hv hr hs => ?_⟩
  let K := IntermediateField.adjoin ℚ (range v)
  have : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin (by
    rintro _ ⟨i, rfl⟩
    exact (hv i).isIntegral)
  have : NumberField K := NumberField.of_module_finite ℚ K
  let w (i) : K := ⟨v i, IntermediateField.subset_adjoin ℚ _ (mem_range_self i)⟩
  have hd : (1:ℝ) ≤ coordinateDegree v := Nat.one_le_cast.mpr (Module.finrank_pos (R:=ℚ) (M:=K))
  let s := (coordinateDegree v : ℝ)^ε
  have h₁ : 1 ≤ s := Real.one_le_rpow hd hε.le
  have htotal : absoluteHeight (∑ i, w i ^ (2 ^ e i)) ≤ a*s := by
    have ha : IsIntegral ℚ (∑ i, v i ^ (2 ^ e i)) := IsIntegral.sum _ fun i _ => (hv i).isIntegral.pow _
    apply hs.root (minpoly.irreducible ha) (isRoot_of_eval _ ?_)
    change Polynomial.aeval (K.val (∑ i, w i ^ (2 ^ e i))) _ = 0
    simp only [map_sum, map_pow]
    exact minpoly.aeval ℚ _
  let S := Finset.univ.filter fun i => v i ∉ Andre.singular
  have hcm (i) (hi : i ∉ S) : absoluteHeight (w i) ≤ M*s := by
    have hh := (hm (v i) (by simpa [S] using hi)).2
    exact (hh.root (minpoly.irreducible (hv i).isIntegral) (isRoot_of_eval (w i) (minpoly.aeval ℚ (v i)))).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr (coord_degree hv i)) hε.le) hM)
  intro t
  refine ⟨hv t, K, inferInstance, inferInstance, w t, isRoot_of_eval (w t) (minpoly.aeval ℚ (v t)), ?_⟩
  by_cases ht : t ∈ S
  swap
  · exact (hcm t ht).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (zero_le_one.trans h₁))
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image S e ⟨t, ht⟩
  obtain ⟨j, hj, hj'⟩ := Finset.exists_max_image S (fun j => absoluteHeight (w j)) ⟨t, ht⟩
  let H := absoluteHeight (w j)
  have hH : 0 ≤ H := CM.Node.ah_nonneg _
  have hlast := largest_power e he w hmax hH (mul_nonneg hM (zero_le_one.trans h₁)) hj' hcm
  have hdif : H - absoluteHeight (w i) ≤ C*((1+ε⁻¹)*s + Real.log (2+2*H)) := by
    have rel := hr i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
    refine (le_abs_self _).trans ((hc K (w i) (w j) rel).trans (mul_le_mul_of_nonneg_left
      (add_le_add (log_bound hd hε) (Real.log_le_log ?_ ?_)) hC))
    · linarith only [CM.Node.ah_nonneg (w i), CM.Node.ah_nonneg (w j)]
    · dsimp only [H]; linarith only [hj' i hi]
  have hp : (2:ℝ)^e i ≤ Q := Finset.single_le_sum (f:=fun j => (2:ℝ)^e j)
    (by intros; positivity) (Finset.mem_univ i)
  have hdif' : (2:ℝ)^e i * (H - absoluteHeight (w i)) ≤ B*((1+ε⁻¹)*s + Real.log (2+2*H)) := by
    refine (mul_le_mul_of_nonneg_left hdif (by positivity)).trans ?_
    rw [← mul_assoc]
    have := Real.log_nonneg (show 1 ≤ 2+2*H by linarith only [hH])
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hp hC).trans
      (le_add_of_nonneg_left zero_le_one)) (by positivity)
  have hconst : 0 ≤ (k-1 : ℕ) + 1 + B*Real.log (4*B) := by
    have := Real.log_nonneg (show 1 ≤ 4*B by linarith only [hB])
    positivity
  have hh : H ≤ T*s := by
    dsimp only [T, Q]
    linarith only [hlast, hdif', htotal, absorb_height_log (zero_lt_one.trans_le hB) hH,
      le_mul_of_one_le_right hconst h₁]
  exact ((hj' t ht).trans hh).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (zero_le_one.trans h₁))

/-- A finite set of possible sums gives subpower height growth in joint degree.
Injectivity permits any subset of slots in a larger Legendre power. -/
theorem power_height (e : Fin k → ℕ) (he : Function.Injective e) {A : Set ℂ}
    (hA : A.Finite) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : Vec k, (∀ i, IsAlgebraic ℚ (v i)) →
      (∀ i j, v i ∉ Andre.singular → v j ∉ Andre.singular → relatedJ (v i) (v j)) →
      (∑ i, v i ^ (2 ^ e i)) ∈ A → coordinateHeights v (C * (coordinateDegree v : ℝ)^ε) := by
  let F := {z ∈ A | IsAlgebraic ℚ z}
  have : Finite F := (hA.subset (show F ⊆ A from fun _ h => h.1)).to_subtype
  choose b hb using fun z : F => exists_coordinateHeights (v:=fun _ : Fin 1 => z.val) fun _ => z.property.2
  obtain ⟨a, ha⟩ := Finite.exists_le b
  obtain ⟨C, hC, h⟩ := power_height_of_growth e he (max 0 a) hε
  refine ⟨C, hC, fun v hv hr hs => h v hv hr ?_⟩
  let z : F := ⟨_, hs, (IsIntegral.sum _ fun i _ => (hv i).isIntegral.pow _).isAlgebraic⟩
  obtain ⟨_, hv'⟩ := exists_coordinateHeights hv
  exact (hb z 0).2.mono (((ha z).trans (le_max_right ..)).trans
    (le_mul_of_one_le_right (le_max_left ..) (Real.one_le_rpow (Nat.one_le_cast.mpr hv'.degree_pos) hε.le)))

end
end ZilberPink.Legendre.HeckeExcess.Orbit

/-! ## Finiteness on level sets of sums of powers of modular invariants -/

namespace ZilberPink.Legendre.HeckeExcess.Orbit
open Set Coordinates TriangleCusp DisjointCusp AffineLine ConjugateCount IsogenyHeight IncidenceCount ModelObj
noncomputable section
variable {k : ℕ}

/-- On a level set of the indicated sum, an irreducible input of
source defect at most two has only finitely many source optima.
The input and the value of the sum may be transcendental. -/
theorem finite_optima_power_sum (Y : Subvariety (power k).X) (hd : (joint k).V.data.e Y ≤ 2)
    {e : Fin k → ℕ} (he : Function.Injective e) {c : ℂ}
    (hY : ∀ x ∈ (Y : Set (power k).X), ∑ i, jInvariant (parameters x i) ^ (2 ^ e i) = c) :
    (optima (joint k).V.data.e (inside (Y : Set (power k).X))).Finite := by
  classical
  obtain ⟨A, hA, hW⟩ := exists_frozen_sums Y hd (fun i => 2 ^ e i) c hY
  choose C hC ht using fun S : Set (Fin k) =>
    power_height (e ∘ places S) (he.comp (places_injective S)) hA (growthExponent_pos (Nat.card ↥S))
  obtain ⟨M, hM⟩ := (finite_range C).bddAbove
  refine ((finite_optima_repeated_growth Y.isClosed M).insert Y).subset ?_
  intro W hw
  by_cases h : W = Y
  · exact .inl h
  have hl : W < Y := lt_of_le_of_ne hw.1 h
  refine .inr ⟨hw, ?_⟩
  intro x hx S i hi hn
  let v := parameters (projection (places S) x)
  have hv (j) : v j = parameters x (places S j) := congrFun (projection_values _ x) j
  have ha (j) : IsAlgebraic ℚ (v j) := (hv j).symm ▸ algebraic_of_mem_arithmeticSlots (places_mem S j)
  have hout (j) : v j ∉ twice := coord_notMem _
  have ord (j) (ho : jInvariant (v j) ∉ Andre.singular) : parameters x (places S j) ∉ exceptional := by
    rw [←hv]
    intro hh
    have hne : v j ≠ 0 ∧ v j ≠ 1 := by simpa [twice] using hout j
    obtain ⟨z, hz, hs, heq⟩ := (exceptional_iff_singular_modulus hne.1 hne.2).mp hh
    exact ho ⟨z, ⟨hz, hs⟩, heq.symm⟩
  have hr (a b) (ha' : jInvariant (v a) ∉ Andre.singular) (hb : jInvariant (v b) ∉ Andre.singular) :
      relatedJ (jInvariant (v a)) (jInvariant (v b)) := by
    apply (periodMatch_iff_correspondence (hout a) (hout b)).mp
    rw [hv, hv]
    exact (hW W hw hl x hx _ (places_mem S a) (ord a ha')).1 _ (places_mem S b) (ord b hb)
  have hs : (∑ j, (jInvariant ∘ v) j ^ (2 ^ (e ∘ places S) j)) ∈ A := by
    simp only [Function.comp_apply, hv]
    exact (hW W hw hl x hx i hi hn).2
  have hh := ht S (jInvariant ∘ v) (fun j => invariant_algebraic (ha j)) hr hs
  obtain ⟨j, rfl⟩ := exists_place (show i ∈ S from hi)
  rw [←hv]
  refine (hh j).2.mono (mul_le_mul (hM (mem_range_self S)) ?_ (by positivity)
    ((hC S).trans (hM (mem_range_self S))))
  exact Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr (invariant_tuple_degree ha)) (growthExponent_pos _).le

variable {B : ModelObj} {f : B.X → (power k).X}
  (hf : B.M.RegularInCharts (power k).M f)

/-- With generic orbit dimension at most three, every
positive-dimensional input inside the image satisfies the defect
bound. The period and source assertions both pass to regular
pullbacks even when the map has positive-dimensional fibers. -/
theorem finite_power_sum_pullback
    (hr : (joint k).V.data.a (hf.imageClosure (whole B.X)) ≤ 3)
    {e : Fin k → ℕ} (he : Function.Injective e) {c : ℂ}
    (h : ∀ x, ∑ i, jInvariant (parameters (f x) i) ^ (2 ^ e i) = c) :
    ((joint k).V.pullback hf).FiniteOptima ∧
    ∀ D : Set B.X, IsClosed D → (optima ((joint k).V.pullback hf).data.δ (inside D)).Finite := by
  let Y := hf.imageClosure (whole B.X)
  let V := (joint k).V
  have hY : (Y : Set (power k).X) ⊆ {u | powers (fun i => 2 ^ e i) u = c} :=
    closure_minimal (image_subset_iff.mpr (fun x _ => h x)) (powers_closed _ _)
  have ht (Z : Subvariety (power k).X) (hz : Z ≤ Y) :
      (optima V.data.e (inside (Z : Set (power k).X))).Finite := by
    by_cases hZ : 0 < sdim Z
    · have ha : V.data.a Z ≤ 3 := (V.domain_mono hz).trans hr
      have hd : V.data.e Z ≤ 2 := by rw [Variation.source_defect_sdim]; omega
      exact finite_optima_power_sum Z hd he (fun _ hx => hY (hz hx))
    refine (finite_singleton Z).subset (fun W hw => ?_)
    apply eq_of_le_of_not_lt (show W ≤ Z from hw.1)
    intro hw'
    have hd := sdim_strictMono (power k).smooth.1 hw'
    have hpos : 0 ≤ sdim W := Int.natCast_nonneg _
    omega
  letI := (power k).M.noetherian
  have hP (Z : Subvariety (power k).X) :
      {W ∈ optima V.data.e (inside (Z : Set (power k).X)) | W ≤ Y}.Finite := by
    have hc := Z.isClosed.inter Y.isClosed
    refine ((finite_maximalMembers_inside hc).biUnion fun T hT => ht T (hT.1.trans inter_subset_right)).subset ?_
    rintro W ⟨hw, hy⟩
    obtain ⟨T, hT, hwt⟩ := exists_maximal_inside hc (subset_inter hw.1 hy)
    exact mem_iUnion₂.mpr ⟨T, hT, optimal_restrict hw hwt (hT.1.trans inter_subset_left)⟩
  have hall (D : Set B.X) (hd : IsClosed D) :
      (optima (V.pullback hf).data.e (inside D) ∪ optima (V.pullback hf).data.δ (inside D)).Finite :=
    (finite_selected_pullbacks hf (· ≤ Y) hP hd).subset (fun W hw =>
      ⟨hw, closure_mono (image_mono (subset_univ _))⟩)
  exact ⟨fun _ hd => (hall _ hd).subset subset_union_left, fun _ hd => (hall _ hd).subset subset_union_right⟩

/-- A direct case of the formal atypicality assertion, including
the singular-image criterion. No neatness assumption is needed. -/
theorem maximal_atypical_power_sum
    (hr : (joint k).V.data.a (hf.imageClosure (whole B.X)) ≤ 3)
    {e : Fin k → ℕ} (he : Function.Injective e) {c : ℂ}
    (h : ∀ x, ∑ i, jInvariant (parameters (f x) i) ^ (2 ^ e i) = c)
    {z : B.X} {Γ : Subgroup (RationalChange (joint k).r)}
    (hg : ((joint k).V.pullback hf).monodromyGroup z ≤ Γ)
    (hl : ((joint k).V.pullback hf).DomainLevel B.smooth z Γ)
    (hp : IsProperMap (((joint k).V.pullback hf).hodgePeriodMap hg B.smooth)) :
    (maximalMembers (BKU.atypical ((joint k).V.pullback hf) hg)).Finite :=
  Variation.FiniteOptima.maximal_atypical (finite_power_sum_pullback hf hr he h).1 hg hl hp
end
end ZilberPink.Legendre.HeckeExcess.Orbit
