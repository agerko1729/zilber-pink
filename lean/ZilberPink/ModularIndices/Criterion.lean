import ZilberPink.ModularIndices.Relations
import ZilberPink.ModularIndices.Bounds
import ZilberPink.ABZExceptional

/-!
# An arithmetic criterion for finiteness in Legendre powers

Concentrate on algebraic optimal points at which every non-CM slot
has an isogenous partner and there are at least three non-CM slots.
A bound on the minimum positive index of just one non-CM pair per
point would suffice. This uniform bound remains open here.
-/

/-!
## A criterion using algebraic points on arithmetic inputs

In each smaller or equal power it suffices to treat algebraic tuples
with at least three non-CM slots, each of which shares its isogeny
class with another slot.
-/

namespace ZilberPink.Legendre.HeckeExcess.Orbit

open Set Coordinates DisjointCusp TriangleCusp ModelObj Factors AffineLine IsogenyHeight
noncomputable section
variable {k : ℕ}

/-- Distinctness refers to indices. The parameter values may coincide. -/
def ResidualTuple (x : (power k).X) : Prop :=
  (∀ i, IsAlgebraic ℚ (parameters x i)) ∧
  (∀ i, parameters x i ∉ exceptional → ∃ j, i ≠ j ∧ PeriodMatch (parameters x i) (parameters x j)) ∧
  2 < {i | parameters x i ∉ exceptional}.ncard

/-- Closure of a set of algebraic tuples in the Legendre power. -/
theorem closure_algebraic_parameters {T : Set (power k).X}
    (ha : ∀ x ∈ T, ∀ i, IsAlgebraic ℚ (parameters x i)) :
    Chow.DefinedOverAlgebraics (power k).M.chow (closure T) := by
  apply ((DisjointCusp.stable k).definedOverAlgebraics_iff_invariant isClosed_closure).mpr
  intro σ
  rw [((DisjointCusp.stable k).act σ).image_closure]
  have he : EqOn ((DisjointCusp.stable k).act σ) id T := fun x hx =>
    parameters_injective (funext fun i => ((ordinary_parameters k).equivariant i σ x).trans (σ.fix (ha x hx i)))
  rw [image_congr he, image_id]

/-- The Zariski closure of any set of algebraic tuples and all its
irreducible components are defined over the algebraic numbers. -/
private theorem residual_complex
    (h : ∀ Y : Subvariety (power k).X, Chow.DefinedOverAlgebraics (power k).M.chow (Y : Set _) →
      {x | point x ∈ optima (joint k).V.data.e (inside (Y : Set _)) ∧ ResidualTuple x}.Finite)
    (Y : Subvariety (power k).X) :
    {x | point x ∈ optima (joint k).V.data.e (inside (Y : Set _)) ∧ ResidualTuple x}.Finite := by
  letI := (power k).M.noetherian
  let T := {x | point x ∈ optima (joint k).V.data.e (inside (Y : Set _)) ∧ ResidualTuple x}
  have ht : closure T ⊆ (Y : Set (power k).X) := closure_minimal (fun _ h => h.1.1 rfl) Y.isClosed
  have hd := closure_algebraic_parameters (T := T) (fun _ hx => hx.2.1)
  refine ((finite_maximalMembers_inside isClosed_closure).biUnion fun Z hz =>
    h Z ((DisjointCusp.stable k).component_defined isClosed_closure hd hz)).subset ?_
  intro x hx
  obtain ⟨Z, hz, he⟩ := exists_maximal_inside isClosed_closure
    (show point x ∈ inside (closure T) from singleton_subset_iff.mpr (subset_closure hx))
  exact mem_iUnion₂.mpr ⟨Z, hz, ⟨he, fun U hu hlt => hx.1.2 U (Subset.trans hu (hz.1.trans ht)) hlt⟩, hx.2⟩

private theorem projected_match (Z : Subvariety (power k).X) (x : (power k).X)
    (i : Fin (Nat.card ↥(arithmeticSlots Z x))) :
    let y := projection (places (arithmeticSlots Z x)) x
    parameters y i ∉ exceptional → ∃ j, i ≠ j ∧ PeriodMatch (parameters y i) (parameters y j) := by
  let S := arithmeticSlots Z x
  let y := projection (places S) x
  have he (l) : parameters y l = parameters x (places S l) := congrFun (projection_values (places S) x) l
  change parameters y i ∉ exceptional → ∃ j, i ≠ j ∧ PeriodMatch (parameters y i) (parameters y j)
  intro hn
  have hi := places_mem S i
  obtain ⟨ha, b, hb, hne, hm⟩ := hi.2.resolve_left ((he i) ▸ hn)
  have hs : b ∈ S := ⟨hb, .inr ⟨(hm.algebraic_iff (coord_notMem _) (coord_notMem _)).mp ha,
    places S i, hi.1, hne.symm, Related.symm hm⟩⟩
  obtain ⟨j, rfl⟩ := exists_place hs
  exact ⟨j, fun h => hne (congrArg _ h), by rwa [he i, he j]⟩

/-- Finiteness for residual optimal points on irreducible arithmetic
inputs in powers up to K implies finiteness of all source optima on
every complex closed input in the K-fold Legendre power. -/
theorem finite_optima_of_residual_points (K : ℕ)
    (h : ∀ k ≤ K, ∀ Y : Subvariety (power k).X, Chow.DefinedOverAlgebraics (power k).M.chow (Y : Set _) →
      {x | point x ∈ optima (joint k).V.data.e (inside (Y : Set _)) ∧ ResidualTuple x}.Finite)
    {X : Set (power K).X} (hX : IsClosed X) :
    (optima (joint K).V.data.e (inside X)).Finite := by
  let Q := fun (m : ℕ) (x : (power m).X) =>
    m ≤ K ∧ (ResidualTuple x ∨ {i | parameters x i ∉ exceptional}.ncard ≤ 2)
  have hQ (m : ℕ) (Y : Subvariety (power m).X) :
      {x | point x ∈ optima (joint m).V.data.e (inside (Y : Set _)) ∧ Q m x}.Finite := by
    by_cases hm : m ≤ K
    swap
    · exact finite_empty.subset fun _ hx => (hm hx.2.1).elim
    let a : (power 0).X := Classical.arbitrary _
    have he : allowed a = exceptional := by
      ext t
      exact ⟨fun h => h.elim id (fun ⟨i,_⟩ => Fin.elim0 i), Or.inl⟩
    have hf := finite_two_unprescribed_points a Y
    rw [he] at hf
    refine ((residual_complex (h m hm) Y).union hf).subset ?_
    rintro x ⟨ho, _, hr | hl⟩
    · exact .inl ⟨ho, hr⟩
    exact .inr ⟨ho, fun _ => exceptional_algebraic, hl⟩
  refine (finite_of_arithmeticSlots hX Q hQ).subset fun Z hZ => ⟨hZ, fun x _ => ?_⟩
  let S := arithmeticSlots Z x
  let y := projection (places S) x
  have hm : Nat.card ↥S ≤ K := by
    rw [Nat.card_coe_set_eq]
    simpa using ncard_le_card S
  refine ⟨hm, ?_⟩
  rcases lt_or_ge 2 {i | parameters y i ∉ exceptional}.ncard with hp | hp
  · refine .inl ⟨fun i => ?_, projected_match Z x, hp⟩
    rw [show parameters y i = parameters x (places S i) from congrFun (projection_values (places S) x) i]
    exact algebraic_of_mem_arithmeticSlots (places_mem S i)
  exact .inr hp

end
end ZilberPink.Legendre.HeckeExcess.Orbit

namespace ZilberPink.Legendre.HeckeExcess.Orbit
open Set Coordinates DisjointCusp TriangleCusp ModelObj Factors AffineLine IsogenyHeight
open private orbits orbit orbit_eq card_orbits from ZilberPink.ModularOrbits.ConstantFactors
open private level level_closed from ZilberPink.ModularIndices.Bounds
noncomputable section
variable {k : ℕ} {x : (power k).X} {i j : Fin k}

private theorem forget_match (hne : i ≠ j) (h : PeriodMatch (parameters x i) (parameters x j)) :
    let S := ({i} : Set (Fin k))ᶜ
    (joint k).V.pointOrbitRank x = (joint (Nat.card ↥S)).V.pointOrbitRank (projection (places S) x) := by
  let S := ({i} : Set (Fin k))ᶜ
  let y := projection (places S) x
  have hh (t) : parameters y t = parameters x (places S t) := congrFun (projection_values _ x) t
  have he : orbits (parameters x) = orbits (parameters y) := by
    have aux (t) (ht : t ∈ S) (hc : parameters x t ∉ exceptional) :
        orbit (parameters x t) ∈ orbits (parameters y) := by
      obtain ⟨u,rfl⟩ := exists_place ht
      exact ⟨u,show parameters y u ∉ exceptional from (hh u).symm ▸ hc,congrArg orbit (hh u)⟩
    apply Subset.antisymm
    · rintro _ ⟨t,hc,rfl⟩
      by_cases ht : t = i
      · subst t
        change orbit (parameters x i) ∈ orbits (parameters y)
        rw [orbit_eq.mpr h]
        exact aux j hne.symm fun hz => hc (exceptional_of_match hz (coord_notMem _) (Related.symm h))
      exact aux t ht hc
    rintro _ ⟨t,hc,rfl⟩
    exact ⟨places S t,show parameters x (places S t) ∉ exceptional from hh t ▸ hc,congrArg orbit (hh t).symm⟩
  have rank {l : ℕ} (z : (power l).X) : (joint l).V.pointOrbitRank z = (orbits (parameters z)).ncard := by
    rw [card_orbits]
    exact (ordinary_decomposition l).rank z
  exact (rank x).trans (he ▸ (rank y).symm)

/-- On a fixed correspondence drop one redundant slot. Its orbit dimension
was already counted by its partner. -/
private theorem finite_optima_on_level (h : ∀ m < k, (joint m).V.FiniteOptima) {D : Set (power k).X}
    (hc : IsClosed D) (he : i ≠ j) {n : ℕ} (hn : 0 < n) :
    (optima (joint k).V.data.e (inside (D ∩ level i j n))).Finite := by
  let S := ({i} : Set (Fin k))ᶜ
  let l := Nat.card ↥S
  let u := projection_regular (places S)
  let V := (joint k).V
  let W := (joint l).V.pullback u
  have hl : l < k := by
    have ht : S ⊂ univ := lt_of_le_of_ne (subset_univ S) (fun hh => (hh.ge (mem_univ i)) rfl)
    exact (ncard_lt_ncard ht).trans_eq (by simp)
  have hf : W.FiniteOptima := (h l hl).regular_pullback u (power l).smooth
  have hr (T : Subvariety (power k).X) (ht : T ∈ inside (D ∩ level i j n)) :
      V.data.e T = W.data.e T := by
    have hr' : V.pointOrbitRank '' (T : Set (power k).X) = W.pointOrbitRank '' (T : Set (power k).X) := by
      apply image_congr
      intro x hx
      exact forget_match he ((periodMatch_iff_correspondence (coord_notMem _) (coord_notMem _)).mpr
        ⟨n,hn,(ht hx).2⟩)
    rw [Variation.source_defect_sdim,Variation.source_defect_sdim]
    exact congrArg (· - sdim T) ((hr' ▸ V.domain_isGreatest T).unique (W.domain_isGreatest T))
  refine (hf _ (hc.inter (level_closed i j hn))).subset fun T hT => ⟨hT.1,fun Z hZ hlt => ?_⟩
  rw [←hr T hT.1,←hr Z hZ]
  exact hT.2 Z hZ hlt

private theorem point_inj : Function.Injective (point : (power k).X → Subvariety (power k).X) :=
  fun _ _ e => singleton_injective (congrArg (fun W : Subvariety (power k).X => (W : Set (power k).X)) e)

/-- Ignore accidental matches with a slot itself, and the zero index
assigned to unmatched slots. -/
def HasBoundedPair (N : ℕ) (x : (power k).X) : Prop :=
  ∃ i j : Fin k, i ≠ j ∧ parameters x i ∉ exceptional ∧
    0 < matchIndex (parameters x i) (parameters x j) ∧ matchIndex (parameters x i) (parameters x j) ≤ N

theorem finite_points_one_bound (h : ∀ m < k, (joint m).V.FiniteOptima) (N : ℕ)
    {D : Set (power k).X} (hc : IsClosed D) :
    {x : (power k).X | point x ∈ optima (joint k).V.data.e (inside D) ∧ HasBoundedPair N x}.Finite := by
  let I := {p : Fin k × Fin k // p.1 ≠ p.2}
  apply (finite_iUnion fun p : I => (finite_Icc 1 N).biUnion fun n hn =>
    (finite_optima_on_level h hc p.property hn.1).preimage point_inj.injOn).subset
  rintro x ⟨ho,i,j,hij,_,hp,hn⟩
  have hm := (matchIndex_pos_iff (coord_notMem _) (coord_notMem _)).mp hp
  have ht := (matchIndex_spec (coord_notMem _) (coord_notMem _) hm).2
  refine mem_iUnion_of_mem (⟨(i,j),hij⟩ : I) (mem_iUnion₂.mpr ⟨_,⟨hp,hn⟩,?_⟩)
  exact optimal_restrict ho (singleton_subset_iff.mpr ⟨ho.1 rfl,ht⟩) inter_subset_left

end
end ZilberPink.Legendre.HeckeExcess.Orbit

namespace ZilberPink.Legendre.HeckeExcess.Orbit
open Set Coordinates DisjointCusp TriangleCusp ModelObj Factors AffineLine IsogenyHeight

noncomputable section

/-- On each irreducible arithmetic input, find one bounded isogeny
between distinct non-CM slots at each residual optimal point.
The cutoff may depend on the input; the pair may depend on the point. -/
def ResidualIndexBound (k : ℕ) : Prop :=
  ∀ Y : Subvariety (power k).X, Chow.DefinedOverAlgebraics (power k).M.chow (Y : Set _) →
    ∃ N, ∀ x : (power k).X, point x ∈ optima (joint k).V.data.e (inside (Y : Set _)) →
      ResidualTuple x → HasBoundedPair N x

/-- Uniformity on arithmetic inputs in powers of size at most K suffices
for source-optimal finiteness on every complex closed input in those powers.
The forward implication gives necessity, with no effective bound. -/
theorem finite_iff_residual_index (K : ℕ) :
    (∀ k ≤ K, (joint k).V.FiniteOptima) ↔ ∀ k ≤ K, ResidualIndexBound k := by
  constructor
  · intro h k hk Y _
    have hf := (h k hk _ Y.isClosed).preimage point_inj.injOn
    let T := {x : (power k).X | point x ∈ optima (joint k).V.data.e (inside (Y : Set _))}
    let n (u : (power k).X × Fin k × Fin k) := matchIndex (parameters u.1 u.2.1) (parameters u.1 u.2.2)
    have ht : (T ×ˢ (univ : Set (Fin k × Fin k))).Finite := hf.prod (toFinite _)
    obtain ⟨N,hN⟩ := (ht.image n).bddAbove
    refine ⟨N,fun x hx hr => ?_⟩
    obtain ⟨i,hi⟩ := nonempty_of_ncard_ne_zero (ne_of_gt ((by decide : 0 < 2).trans hr.2.2))
    obtain ⟨j,hij,hm⟩ := hr.2.1 i hi
    exact ⟨i,j,hij,hi,(matchIndex_spec (coord_notMem _) (coord_notMem _) hm).1,
      hN ⟨(x,i,j),⟨hx,mem_univ _⟩,rfl⟩⟩
  intro h k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk X hX
    refine finite_optima_of_residual_points k ?_ hX
    intro j hj Y hy
    obtain ⟨N,hN⟩ := h j (hj.trans hk) Y hy
    have hg : ∀ m < j, (joint m).V.FiniteOptima := fun m hm => ih m (hm.trans_le hj) (hm.le.trans (hj.trans hk))
    exact (finite_points_one_bound hg N Y.isClosed).subset fun x hx => ⟨hx.1,hN x hx.1 hx.2⟩

end
end ZilberPink.Legendre.HeckeExcess.Orbit
