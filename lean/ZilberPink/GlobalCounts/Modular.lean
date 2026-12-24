import ZilberPink.GlobalCounts.Elliptic
import ZilberPink.ModularIndices.Envelopes

/-! # Modular optima under a polynomial bound on isogeny indices -/

namespace ZilberPink.Legendre.HeckeExcess.Orbit
open Set Coordinates HorizontalDimension RankSections RationalAdvance TriangleCusp DisjointCusp
  AffineLine Factors ConjugateCount IsogenyHeight
open private coord_degree from ZilberPink.ModularOrbits.Counting
noncomputable section
variable {k : ℕ}

private theorem full_presentation (k : ℕ) : Presentation (TriangleCusp.joint k) parameters :=
  (presentation_standard.power ModelObj.origin line k).reindex (fun i => (i,0))
    (fun ⟨i,j⟩ => ⟨i,Prod.ext rfl (Subsingleton.elim _ j)⟩) (fun _ _ => rfl)

private def smallIndex (A e : ℕ) (v : Vec k) : Prop :=
  (∀ i, IsAlgebraic ℚ (v i)) ∧
  ∀ i j, v i ∉ exceptional → matchIndex (v i) (v j) ≤ A * coordinateDegree v^e

private theorem smallIndex.conjugate {v : Vec k} {A e : ℕ} (hv : smallIndex A e v) (σ : ℂ ≃+* ℂ) :
    smallIndex A e (σ ∘ v) := by
  obtain ⟨_,hh⟩ := exists_coordinateHeights hv.1
  refine ⟨fun i => (hh.conjugate σ i).1,fun i j hi => ?_⟩
  rw [Function.comp_apply,Function.comp_apply,matchIndex_map,coordinateDegree_conjugate]
  exact hv.2 i j (fun h => hi (exceptional_stable h σ))

/-- CM discriminants are polynomially bounded in degree without an index hypothesis. -/
private theorem degree_control (A e : ℕ) :
    ∃ B : ℕ, 2 ≤ B ∧ ∀ {k : ℕ} (v : Vec k), (∀ i, v i ∉ twice) →
      smallIndex A e v → Control (periods v) (B * coordinateDegree v^(max 4 e)) := by
  obtain ⟨C,hC,h⟩ := CM.discriminant_power
  obtain ⟨b,hb⟩ := exists_nat_ge C
  let B := max 2 (max b A)
  refine ⟨B,le_max_left ..,fun {_} v hv hs => ?_⟩
  obtain ⟨_,hh⟩ := exists_coordinateHeights hs.1
  refine ⟨fun i hi => ?_,fun i j hi hr => ?_⟩
  · have hn : v i ≠ 0 ∧ v i ≠ 1 := by simpa [twice] using hv i
    have ha : v i ∈ exceptional := ⟨hn.1,hn.2,hi⟩
    have hd := (coord_degree (v := jInvariant ∘ v) (fun l => invariant_algebraic (hs.1 l)) i).trans
      (invariant_tuple_degree hs.1)
    have hm : discIndex (v i) ≤ b * coordinateDegree v^4 := by
      apply Nat.cast_le (α := ℝ) |>.mp
      rw [Nat.cast_mul,Nat.cast_pow]
      exact (h _ ha).trans (mul_le_mul hb
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hd) _) (by positivity) (Nat.cast_nonneg _))
    refine ⟨_,hm.trans (Nat.mul_le_mul ((le_max_left ..).trans (le_max_right ..))
      (Nat.pow_le_pow_right hh.degree_pos (le_max_left ..))),?_⟩
    exact CM.primitivePoints_subset _ (mem_discIndex ha).2
  apply (matchIndex_le_iff (hv i) (hv j) (PlaneGraph.mem_pick (hv i)) (PlaneGraph.mem_pick (hv j)) hr _).mp
  exact (hs.2 i j (fun h => hi h.2.2)).trans (Nat.mul_le_mul ((le_max_right ..).trans (le_max_right ..))
    (Nat.pow_le_pow_right hh.degree_pos (le_max_right ..)))

private theorem finite_index_tuple (A e k : ℕ) (Y : Subvariety (power k).X) :
    {x : (power k).X | point x ∈ optima (TriangleCusp.joint k).V.data.e (inside (Y : Set _)) ∧
      smallIndex A e (parameters x)}.Finite := by
  let V := (TriangleCusp.joint k).V
  let T := {x ∈ optimalPoints V Y | smallIndex A e (parameters x)}
  have ht : T ⊆ optimalPoints V Y := fun _ h => h.1
  obtain ⟨S,hS⟩ := optimal_parameter_conjugation Y
  obtain ⟨B,hB,h⟩ := degree_control A e
  let P := full_presentation k
  obtain ⟨m,hm⟩ := P.intrinsicHeight
  obtain ⟨c,hc⟩ := lieDenominator_le_intrinsicHeight V
  let t := m * (9*((TriangleCusp.joint k).r*(TriangleCusp.joint k).r))
  refine finite_of_degree_bound ((subpower_points V Y).mono ht) parameters S
    (fun _ hx => hx.2.1) ?_ (c*B^t) (max 4 e*t) ?_
  · rintro σ hσ x ⟨ho,hx⟩
    obtain ⟨y,hy,ho⟩ := hS σ hσ x ho
    exact ⟨y,⟨ho,hy.symm ▸ hx.conjugate σ⟩,hy⟩
  rintro x ⟨_,hx⟩
  obtain ⟨_,hh⟩ := exists_coordinateHeights hx.1
  have hpos : 2 ≤ B * coordinateDegree (parameters x)^(max 4 e) :=
    hB.trans (le_mul_of_one_le_right (Nat.zero_le _) (one_le_pow₀ hh.degree_pos))
  have hi := hm (mem_singleton x) (CM.maximal_at_singleton V x) hpos (h _ (P.1 x) hx)
  rw [mul_assoc,pow_mul (coordinateDegree (parameters x)),← mul_pow,pow_mul]
  exact (hc (point x)).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hi _))

/-- The selected slots are exactly the CM constants and the algebraic
constants matching a different constant slot. The degree is that of the
joint Legendre parameters of these slots. -/
def RepeatedIndexBound (A e : ℕ) (Z : Subvariety (power k).X) : Prop :=
  ∀ x ∈ (Z : Set (power k).X),
    let S := arithmeticSlots Z x
    ∀ i ∈ S, ∀ j ∈ S, parameters x i ∉ exceptional →
      matchIndex (parameters x i) (parameters x j) ≤
        A * coordinateDegree (parameters (projection (places S) x))^e

/-- There is no bound on ordinary Weil height, on the algebraic degree,
or on any moving or transcendental slot. -/
theorem finite_optima_repeated_index_bound {X : Set (power k).X} (hX : IsClosed X) (A e : ℕ) :
    {Z ∈ optima (TriangleCusp.joint k).V.data.e (inside X) | RepeatedIndexBound A e Z}.Finite := by
  refine (finite_of_arithmeticSlots hX (fun _ x => smallIndex A e (parameters x)) (finite_index_tuple A e)).subset ?_
  rintro Z ⟨ho,h⟩
  refine ⟨ho,fun x hx => ?_⟩
  let S := arithmeticSlots Z x
  have he i : parameters (projection (places S) x) i = parameters x (places S i) :=
    congrFun (projection_values _ x) i
  refine ⟨fun i => (he i).symm ▸ algebraic_of_mem_arithmeticSlots (places_mem S i),fun i j => ?_⟩
  rw [he i,he j]
  exact h x hx _ (places_mem S i) _ (places_mem S j)

/-- Only the logarithmic heights of the repeated, algebraic, non-CM
invariants enter this test. -/
def RepeatedPolynomialHeight (C : ℝ) (e : ℕ) (Z : Subvariety (power k).X) : Prop :=
  ∀ x ∈ (Z : Set (power k).X),
    let S := arithmeticSlots Z x
    ∀ i ∈ S, parameters x i ∉ exceptional →
      HeightAtMost (minpoly ℚ (jInvariant (parameters x i)))
        (C * (coordinateDegree (parameters (projection (places S) x)):ℝ)^e)

private theorem index_of_polynomial_height (C : ℝ) (e : ℕ) :
    ∃ A t : ℕ, ∀ {k : ℕ} (v : Vec k), (∀ i, v i ∉ twice) → (∀ i, IsAlgebraic ℚ (v i)) →
      (∀ i, v i ∉ exceptional → HeightAtMost (minpoly ℚ (jInvariant (v i)))
        (C * (coordinateDegree v:ℝ)^e)) → smallIndex A t v := by
  obtain ⟨B,hB,hcm⟩ := CM.singular_height_subpower 1 zero_lt_one
  obtain ⟨m,hm⟩ := polynomial_indices (max C B)
  refine ⟨3^m,(e+1)*m,fun {_} v hv ha hh => ?_⟩
  obtain ⟨_,hu⟩ := exists_coordinateHeights ha
  let d := coordinateDegree v
  let D := d^(e+1)
  have hd : d ≤ D := Nat.le_self_pow (Nat.succ_ne_zero e) _
  have hn : 1 ≤ D := hu.degree_pos.trans_le hd
  have hdeg : coordinateDegree (jInvariant ∘ v) ≤ D := (invariant_tuple_degree ha).trans hd
  have hj i := invariant_algebraic (ha i)
  have hg : coordinateHeights (jInvariant ∘ v) (max C B * D) := by
    intro i
    refine ⟨hj i,?_⟩
    by_cases hi : v i ∈ exceptional
    · obtain ⟨_,hh'⟩ := hcm (jInvariant (v i)) (by rw [Andre.singular_eq]; exact ⟨_,hi,rfl⟩)
      rw [Real.rpow_one] at hh'
      exact hh'.mono (mul_le_mul (le_max_right ..)
        (Nat.cast_le.mpr ((coord_degree (v:=jInvariant ∘ v) hj i).trans hdeg))
        (Nat.cast_nonneg _) (hB.trans (le_max_right ..)))
    have hb : (d:ℝ)^e ≤ D := by
      rw [← Nat.cast_pow]
      exact Nat.cast_le.mpr (Nat.pow_le_pow_right hu.degree_pos (Nat.le_succ e))
    exact (hh i hi).mono (mul_le_mul (le_max_left ..) hb (by positivity) (hB.trans (le_max_right ..)))
  have ht := (hm v hv (.inr ⟨hdeg,hg⟩)).2
  refine ⟨ha,fun i j _ => (ht i j).trans ?_⟩
  rw [pow_mul,← mul_pow]
  exact Nat.pow_le_pow_left (show 2+D ≤ 3*D by omega) _

/-- The height exponent can be any natural number. -/
theorem finite_optima_repeated_polynomial_height {X : Set (power k).X} (hX : IsClosed X) (C : ℝ) (e : ℕ) :
    {Z ∈ optima (TriangleCusp.joint k).V.data.e (inside X) | RepeatedPolynomialHeight C e Z}.Finite := by
  obtain ⟨A,t,h⟩ := index_of_polynomial_height C e
  refine (finite_of_arithmeticSlots hX (fun _ x => smallIndex A t (parameters x)) (finite_index_tuple A t)).subset ?_
  rintro Z ⟨ho,hZ⟩
  refine ⟨ho,fun x hx => ?_⟩
  let S := arithmeticSlots Z x
  have he i : parameters (projection (places S) x) i = parameters x (places S i) :=
    congrFun (projection_values _ x) i
  refine h _ (fun i => coord_notMem _) (fun i => (he i).symm ▸ algebraic_of_mem_arithmeticSlots (places_mem S i)) ?_
  intro i
  rw [he i]
  exact hZ x hx _ (places_mem S i)

end
end ZilberPink.Legendre.HeckeExcess.Orbit
